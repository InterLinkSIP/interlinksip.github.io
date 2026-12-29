#!/usr/bin/env python3
"""InterLink — administration locale pour Debian + linphonec, Python 3 standard."""
import base64, configparser, getpass, hashlib, hmac, http.server, ipaddress, json
import os, pwd, re, secrets, shutil, subprocess, sys, tempfile, time, threading, ssl, socket
import http.client, urllib.request, urllib.error, stat, struct
from pathlib import Path
from urllib.parse import urlsplit, urlencode, quote, parse_qs
from http.cookies import SimpleCookie, CookieError

APP = Path("/opt/vto-admin/vto-admin.py")
APP_VERSION = "1.0.0"
CREDENTIALS = Path("/etc/vto-admin/admin.json")
UNIT = "linphone-sip.service"
WEB_UNIT = "vto-admin.service"
STOP_DROP = Path("/etc/systemd/system/linphone-sip.service.d/30-stop.conf")
STOP_SETTINGS = "[Service]\nExecStop=-/usr/bin/timeout 5s /usr/bin/linphonecsh exit\nTimeoutStopSec=12s\n"
PORT = 8765
TLS_PORT = 8443
LAN_CONF = Path("/etc/vto-admin/lan.json")
TLS_DIR = Path("/etc/vto-admin/tls")
DISCOVERY_CONF = Path("/etc/vto-admin/discovery.json")
DISCOVERY_TLS = Path("/etc/vto-admin/tls-discovery")
NET_ROOT = Path("/var/lib/rasip-network")
NET_REQUEST = NET_ROOT/"incoming"/"request.json"
NET_STATUS = NET_ROOT/"status.json"
NET_HELPER = Path("/usr/local/sbin/rasip-network.py")
NET_ACTION = "rasip-network-action.service"
NET_WATCH = "rasip-network-watch.service"
NET_TIMER = "rasip-network-watch.timer"
NET_SUDOERS = Path("/etc/sudoers.d/rasip-network")
SYSCTL = "/usr/bin/systemctl"
CFG = Path.home() / ".linphonerc"
STATE = Path.home() / ".local/state/vto-admin"
BACKUP = STATE / "precedente.linphonerc"
BOX_INFO = STATE / "boitier.json"
VTO_TRUST = STATE / "vto-certificat.json"
CPU_SAMPLE = None
SUDOERS = Path("/etc/sudoers.d/vto-admin")
UPDATE_ROOT = Path("/var/lib/vto-admin-update")
UPDATE_REQUEST = UPDATE_ROOT/"incoming"/"request.json"
UPDATE_STATUS = UPDATE_ROOT/"status.json"
UPDATE_AUTH = Path("/etc/vto-admin/update-auth.json")
UPDATE_HELPER = Path("/usr/local/sbin/vto-admin-updater.py")
UPDATE_UNIT = "vto-admin-update.service"
UPDATE_MAX = 1048576
LOCK = threading.RLock()
TOKEN = secrets.token_urlsafe(32)
AUTH_FAILURES={}
AUTH_LOCK=threading.Lock()
ROOM = re.compile(r"[0-9]{1,12}\Z")
IDENTITY = re.compile(r"^sip:([0-9]{1,12})@([^;> ]+)", re.I)
PROXY = re.compile(r"^sip:([0-9.]+)(?::([0-9]+))?(?:;transport=udp)?$", re.I)

def config(raw):
    c = configparser.ConfigParser(interpolation=None, delimiters=("=",), strict=True)
    c.optionxform = str
    c.read_string(raw)
    return c

def sections(c, prefix):
    return sorted((s for s in c.sections() if re.fullmatch(prefix+r"_[0-9]+",s)),
                  key=lambda s:int(s.rsplit("_",1)[1]))

def extract(c):
    proxies = sections(c,"proxy")
    auth = {c[s].get("username"): dict(c[s]) for s in sections(c,"auth_info")}
    rooms=[]; endpoint=None
    for s in proxies:
        p=c[s]; m=IDENTITY.match(p.get("reg_identity","")); addr=PROXY.fullmatch(p.get("reg_proxy",""))
        if not m or not addr: raise ValueError("Compte SIP non standard : configuration préservée.")
        room=m.group(1); ip=str(ipaddress.IPv4Address(addr.group(1))); port=int(addr.group(2) or 5060)
        if endpoint and endpoint != (ip,port): raise ValueError("Plusieurs serveurs SIP : modification non prise en charge.")
        endpoint=(ip,port)
        rooms.append({"room":room,"has_password":bool(auth.get(room,{}).get("ha1") or auth.get(room,{}).get("passwd"))})
    if not rooms: raise ValueError("Aucune chambre existante : configurer d'abord Linphone.")
    if len({r["room"] for r in rooms})!=len(rooms): raise ValueError("Chambres en double.")
    return {"ip":endpoint[0],"port":endpoint[1],"rooms":rooms}

def setup_settings(c):
    # An empty installation is intentional only if there are no existing
    # proxy/auth/account sections. Never classify an unsupported account as blank.
    if sections(c,"proxy"):return extract(c)
    if any(re.match(r"^(?:proxy|auth_info|account)(?:_|$)",name,re.I) for name in c.sections()):
        raise ValueError("Configuration SIP non reconnue : aucun compte ne sera écrasé.")
    if c.has_section("sip") and c["sip"].get("default_proxy","-1") not in ("-1",""):
        raise ValueError("Compte SIP par défaut non reconnu : configuration préservée.")
    return {"ip":"","port":5060,"rooms":[]}

def validate(data):
    if not isinstance(data, dict): raise ValueError("Données invalides.")
    try: ip=ipaddress.IPv4Address(str(data["ip"])); port=int(data["port"])
    except (ValueError, KeyError, TypeError): raise ValueError("Adresse IPv4 ou port incorrect.")
    if ip.is_unspecified or ip.is_loopback or ip.is_multicast or not ip.is_private or not 1<=port<=65535:
        raise ValueError("Utilisez une adresse IPv4 privée du VTO et un port de 1 à 65535.")
    rows=data.get("rooms")
    if not isinstance(rows,list) or not 1<=len(rows)<=32: raise ValueError("Entre 1 et 32 chambres.")
    clean=[]; seen=set()
    for row in rows:
        if not isinstance(row,dict): raise ValueError("Chambre incorrecte.")
        number=str(row.get("room","")).strip(); password=row.get("password","")
        if not ROOM.fullmatch(number) or number in seen: raise ValueError("Numéro de chambre invalide ou en double.")
        if not isinstance(password,str) or len(password)>128 or any(ord(ch)<32 or ord(ch)==127 for ch in password):
            raise ValueError("Mot de passe SIP invalide.")
        seen.add(number); clean.append((number,password))
    return str(ip), port, clean

def build(raw, data, imported=None):
    c=config(raw); setup_settings(c)
    ip,port,rows=validate(data)
    proxies=sections(c,"proxy"); auths=sections(c,"auth_info")
    existing={IDENTITY.match(c[s]["reg_identity"]).group(1):dict(c[s]) for s in proxies}
    creds={c[s].get("username"):dict(c[s]) for s in auths}
    if imported is not None: creds=imported
    template=dict(c[proxies[0]]) if proxies else {}
    for s in proxies+auths: c.remove_section(s)
    host=ip if port==5060 else f"{ip}:{port}"
    for i,(room,password) in enumerate(rows):
        if not password and not (creds.get(room,{}).get("ha1") or creds.get(room,{}).get("passwd")):
            raise ValueError(f"Mot de passe requis pour la chambre {room}.")
        p=existing.get(room,template).copy()
        if room not in existing:
            # Identité unique et pas de dépendance héritée d'un autre compte.
            for k in ("idkey","depends_on","nat_policy_ref","ref_key","contact_parameters","contact_uri_parameters"):
                p.pop(k,None)
        p.update(reg_proxy=f"sip:{host}",reg_identity=f"sip:{room}@{host}",
                 reg_sendregister="1",reg_expires="3600",publish="0")
        p.pop("reg_route",None)
        c[f"proxy_{i}"]=p
        if password:
            ha1=hashlib.md5(f"{room}:VDP:{password}".encode(), usedforsecurity=False).hexdigest()
            a={"username":room,"ha1":ha1,"realm":"VDP","domain":room,"algorithm":"MD5"}
        else: a=creds[room].copy()
        c[f"auth_info_{i}"]=a
    if not c.has_section("sip"): c.add_section("sip")
    c["sip"]["default_proxy"]="0"
    import io
    buf=io.StringIO(); c.write(buf,space_around_delimiters=False)
    return buf.getvalue()

def atomic(path, content):
    path.parent.mkdir(mode=0o700,parents=True,exist_ok=True)
    fd,tmp=tempfile.mkstemp(prefix=".vto-",dir=path.parent)
    try:
        with os.fdopen(fd,"w",encoding="utf-8") as f:
            f.write(content); f.flush(); os.fsync(f.fileno())
        os.replace(tmp,path)
        d=os.open(path.parent,os.O_DIRECTORY)
        try: os.fsync(d)
        finally: os.close(d)
    finally:
        if os.path.exists(tmp): os.unlink(tmp)

def system(action):
    subprocess.run(["/usr/bin/sudo","-n",SYSCTL,action,UNIT],check=True,
                   stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL,timeout=45)

def stopped():
    """Ne jamais réécrire linphonerc si Linphone peut encore y accéder."""
    out=subprocess.run([SYSCTL,"show",UNIT,"--property=ActiveState,MainPID,ControlPID,ControlGroup"],
                       capture_output=True,text=True,check=True,timeout=8).stdout
    state=dict(line.split("=",1) for line in out.splitlines() if "=" in line)
    if (state.get("ActiveState") not in ("inactive","failed")
            or state.get("MainPID")!="0" or state.get("ControlPID")!="0"):
        return False
    group=state.get("ControlGroup")
    if group:
        # Debian 13 utilise cgroup v2 ; vérifier également les processus enfants.
        try:
            return "populated 0" in (Path("/sys/fs/cgroup") / group.lstrip("/") / "cgroup.events").read_text().splitlines()
        except FileNotFoundError:
            return not (Path("/sys/fs/cgroup") / group.lstrip("/")).exists()
    return True

def stop_sip():
    try:
        system("stop")
    except (OSError,subprocess.SubprocessError):
        # Un arrêt forcé par systemd peut être signalé comme un échec.
        pass
    if not stopped():
        raise RuntimeError("Arrêt du service non confirmé : configuration non modifiée.")

def start_sip():
    system("start")
    # Vérifie aussi que le programme reste actif après son lancement.
    time.sleep(2)
    if not sysinfo()["active"]: raise RuntimeError("Service SIP inactif.")

def recover_sip():
    try:
        if not sysinfo()["active"]:
            start_sip()
        return True
    except Exception:
        return False

def restart_sip():
    try:
        stop_sip()
        start_sip()
    except Exception:
        if recover_sip():
            raise RuntimeError("Redémarrage non confirmé, mais le service SIP est actif. Vérifiez les chambres.")
        raise RuntimeError("Redémarrage impossible : vérifiez le service SIP depuis SSH.")

def sysinfo():
    out=subprocess.run([SYSCTL,"show",UNIT,"--property=ActiveState,UnitFileState,MemoryCurrent,MemoryPeak,MainPID"],
                       capture_output=True,text=True,timeout=8).stdout
    values=dict(line.split("=",1) for line in out.splitlines() if "=" in line)
    mem=values.get("MemoryCurrent","")
    return {"active":values.get("ActiveState")=="active","enabled":values.get("UnitFileState")=="enabled",
            "memory":round(int(mem)/1048576,1) if mem.isdigit() else None,
            "memory_peak":round(int(values["MemoryPeak"])/1048576,1) if values.get("MemoryPeak","").isdigit() and int(values["MemoryPeak"])<2**63 else None,
            "pid":values.get("MainPID","0"),"state":values.get("ActiveState","unknown")}

def registration_states(output):
    """Read only the identity and registered flag reported by Linphone."""
    states={}
    for block in re.split(r"(?m)^\s*\*+\s*Proxy\s+\d+[^\n]*\n",output):
        identity=re.search(r"(?m)^\s*identity:\s*.*?sip:([0-9]{1,12})@",block)
        registered=re.search(r"(?m)^\s*registered:\s*(yes|no)\s*$",block,re.I)
        if identity and registered:
            room=identity.group(1)
            states[room]=registered.group(1).lower()=="yes" if room not in states else None
    return states

def sip_status():
    try:
        r=subprocess.run(["/usr/bin/linphonecsh","generic","proxy list"],
                         capture_output=True,text=True,timeout=4)
        if r.returncode!=0: return {}
        return registration_states(r.stdout)
    except (OSError,subprocess.SubprocessError):
        return {}

# The monitor runs in the existing unprivileged service, not in the browser.
# All checks and recovery share LOCK with configuration and maintenance operations.
MONITOR_FILE = STATE / "sip-monitor.json"
MONITOR_INTERVAL = 30
MONITOR_GRACE = 180
MONITOR_FAILURE = 180
MONITOR_STABLE = 180
MONITOR_COOLDOWN = 600
MONITOR_MAX_ATTEMPTS = 2
MONITOR_HISTORY = 80

def vto_reachable(ip):
    # A TCP handshake only: not a SIP/DMSS health check and no credentials sent.
    address=ipaddress.IPv4Address(ip)
    if not address.is_private or address.is_loopback or address.is_multicast or address.is_unspecified or address.is_link_local:
        return False
    try:
        with socket.create_connection((str(address),443),timeout=2):
            return True
    except OSError:
        return False

def sip_idle():
    # Upstream linphonec 'calls' prints "No active call." when the list is empty.
    # A timeout, active call, or unknown output must never authorize a restart.
    try:
        result=subprocess.run(["/usr/bin/linphonecsh","generic","calls"],capture_output=True,text=True,timeout=4)
        return result.returncode==0 and re.fullmatch(r"No active calls?\.?",result.stdout.strip(),re.I) is not None
    except (OSError,subprocess.SubprocessError):
        return False

class SipMonitor:
    def __init__(self):
        self.data={"auto":False,"attempts":[],"events":[]}
        self.valid=True
        self.status="starting"
        self.message="Premier contrôle en attente."
        self.last_check=None
        self.reachable=None
        self.registered=None
        self.total=None
        self.bad_since=None
        self.good_since=None
        self.fault=None
        self.identity=None
        self.last_tick=None
        self.grace_until=time.monotonic()+MONITOR_GRACE

    def load(self):
        try:
            if MONITOR_FILE.stat().st_size>131072: raise ValueError
            d=json.loads(MONITOR_FILE.read_text())
            if not isinstance(d,dict) or type(d.get("auto")) is not bool: raise ValueError
            attempts=d.get("attempts")
            if not isinstance(attempts,list) or len(attempts)>MONITOR_MAX_ATTEMPTS or any(type(a) is not int or not 0<=a<4102444800 for a in attempts):
                raise ValueError
            events=d.get("events")
            if not isinstance(events,list) or len(events)>MONITOR_HISTORY:raise ValueError
            for event in events:
                if not isinstance(event,dict) or type(event.get("time")) is not int or not 0<=event["time"]<4102444800 or not isinstance(event.get("message"),str) or not 1<=len(event["message"])<=240:
                    raise ValueError
            self.data={"auto":d["auto"],"attempts":attempts,"events":[{"time":e["time"],"message":e["message"]} for e in events]}
        except FileNotFoundError:
            pass
        except (OSError,ValueError,TypeError):
            self.valid=False
            self.status="storage_error"
            self.message="Historique illisible : réparation automatique bloquée. Vérifiez le stockage."
    
    def persist(self,data):
        if not self.valid:raise RuntimeError("Historique SIP illisible : réparation automatique bloquée.")
        try:
            atomic(MONITOR_FILE,json.dumps(data,ensure_ascii=False,separators=(",",":")))
        except OSError:
            self.valid=False
            self.status="storage_error"
            self.message="Écriture du journal impossible : réparation automatique bloquée."
            raise RuntimeError(self.message) from None
        self.data=data

    def event(self,message,**change):
        entry={"time":int(time.time()),"message":message}
        data={**self.data,**change,"events":(self.data["events"]+[entry])[-MONITOR_HISTORY:]}
        self.persist(data)

    def report(self,status,message,log=True):
        if self.valid and log and status!=self.status:
            self.event(message)
        self.status=status
        self.message=message
    
    def snapshot(self):
        return {"auto":self.data["auto"] and self.valid,"valid":self.valid,"status":self.status,
                "message":self.message,"last_check":self.last_check,"reachable":self.reachable,
                "registered":self.registered,"total":self.total,"attempts":len(self.data["attempts"]),
                "max_attempts":MONITOR_MAX_ATTEMPTS,"events":list(reversed(self.data["events"]))}

    def set_auto(self,data):
        if not isinstance(data,dict) or type(data.get("auto")) is not bool:
            raise ValueError("Choisissez un mode de surveillance valide.")
        if data["auto"]!=self.data["auto"]:
            self.event("Réparation automatique activée." if data["auto"] else "Réparation automatique désactivée.",auto=data["auto"])
            self.grace_until=time.monotonic()+MONITOR_GRACE
            self.bad_since=self.good_since=None
            self.fault=None
        return self.snapshot()

    def defer(self,now):
        self.bad_since=self.good_since=None
        self.fault=None
        self.grace_until=now+MONITOR_GRACE

    def tick(self):
        now=time.monotonic()
        if not self.valid:return
        # A long gap in samples must not count as an observed continuous failure.
        if self.last_tick is not None and now-self.last_tick>MONITOR_INTERVAL+20:
            self.defer(now)
        self.last_tick=now
        if network_busy() or update_busy() or recovery_public():
            self.defer(now)
            self.reachable=self.registered=self.total=None
            self.report("maintenance","Contrôle suspendu pendant la maintenance.",log=False)
            return
        raw=CFG.read_text()
        cfg=setup_settings(config(raw))
        if not cfg["rooms"]:
            self.defer(now)
            self.reachable=self.registered=self.total=None
            self.report("awaiting_setup","En attente de la première configuration SIP.",log=False)
            return
        rooms=tuple(sorted(r["room"] for r in cfg["rooms"]))
        svc=sysinfo()
        signature=(cfg["ip"],cfg["port"],rooms,svc["pid"],svc["enabled"],svc["state"])
        if signature!=self.identity:
            self.identity=signature
            self.defer(now)
        self.last_check=int(time.time())
        self.total=len(rooms)
        states=sip_status() if svc["active"] else {}
        self.registered=sum(states.get(room) is True for room in rooms) if svc["active"] and all(type(states.get(room)) is bool for room in rooms) else None
        self.reachable=vto_reachable(cfg["ip"])
        if svc["active"] and self.registered==self.total and self.reachable:
            self.bad_since=None
            self.fault=None
            if self.good_since is None:self.good_since=now
            if self.data["attempts"] and now-self.good_since>=MONITOR_STABLE:
                self.event("Inscriptions stables depuis trois minutes : compteur de tentatives réinitialisé.",attempts=[])
            self.report("healthy",f"{self.total}/{self.total} comptes inscrits ; port HTTPS VTO joignable. Test DMSS indépendant.")
            return raw,svc,states,now
        self.good_since=None
        if not svc["enabled"]:
            self.bad_since=None
            self.report("disabled_unit","Service SIP non activé au démarrage : aucune réparation.")
            return
        if svc["state"] not in ("active","inactive","failed"):
            self.defer(now)
            self.report("transition","Service SIP en transition : contrôle reporté.",log=False)
            return
        if not self.reachable:
            self.defer(now)
            self.report("unreachable","Port HTTPS du VTO non joignable : aucun redémarrage SIP.")
            return
        if svc["active"] and self.registered is None:
            self.bad_since=None
            self.fault=None
            self.report("unknown","État des inscriptions non confirmé : aucune réparation automatique.")
            return
        fault="stopped" if not svc["active"] else "registration"
        detail="Service SIP arrêté." if fault=="stopped" else f"{self.registered}/{self.total} comptes inscrits."
        if now<self.grace_until:
            self.bad_since=None
            self.fault=None
            self.report("settling",detail+" Attente de stabilisation.",log=False)
            return
        if self.fault!=fault or self.bad_since is None:
            self.fault=fault
            self.bad_since=now
        duration=now-self.bad_since
        if duration<MONITOR_FAILURE:
            self.report("degraded",detail+" Incident en cours d'observation.")
            return
        if not self.data["auto"]:
            self.report("alert",detail+" Intervention automatique désactivée.")
            return
        if len(self.data["attempts"])>=MONITOR_MAX_ATTEMPTS:
            self.report("limit",detail+" Limite atteinte : diagnostic manuel nécessaire.")
            return
        wall=int(time.time())
        if self.data["attempts"] and wall-self.data["attempts"][-1]<MONITOR_COOLDOWN:
            self.report("cooldown",detail+" Attente avant une nouvelle tentative.")
            return
        # Recheck blockers and the unit immediately before attempting recovery.
        if network_busy() or update_busy():
            self.defer(now)
            self.report("maintenance","Contrôle suspendu pendant la maintenance.",log=False)
            return
        if not vto_reachable(cfg["ip"]):
            self.defer(now)
            self.reachable=False
            self.report("unreachable","Port HTTPS du VTO non joignable : aucun redémarrage SIP.")
            return
        verify=sysinfo()
        if any(verify[k]!=svc[k] for k in ("active","pid","state","enabled")):
            self.defer(now)
            self.report("transition","Service SIP modifié : contrôle reporté.",log=False)
            return
        if fault=="registration":
            latest=sip_status()
            if any(type(latest.get(room)) is not bool for room in rooms) or all(latest.get(room) is True for room in rooms):
                self.defer(now)
                self.report("transition","État SIP modifié : contrôle reporté.",log=False)
                return
            if not sip_idle():
                self.report("call_guard","Appel en cours ou état des appels inconnu : redémarrage reporté.")
                return
        elif not stopped():
            self.defer(now)
            self.report("transition","Arrêt SIP non confirmé : démarrage reporté.",log=False)
            return
        # Reserve the attempt durably *before* touching SIP. A reboot or web
        # update cannot bypass the incident limit or cooldown.
        verb="Redémarrage" if fault=="registration" else "Démarrage"
        self.event(verb+" SIP automatique tenté.",attempts=self.data["attempts"]+[wall])
        self.status="repairing"
        self.message=verb+" SIP en cours."
        try:
            if fault=="registration":restart_sip()
            else:start_sip()
        except Exception:
            self.report("repair_failed","Intervention SIP non confirmée. Vérification différée.")
        else:
            self.report("repair_done","Service SIP lancé ; inscriptions à vérifier après stabilisation.")
        finally:
            self.defer(time.monotonic())

MONITOR=SipMonitor()

def monitor_worker():
    while True:
        if not LOCK.acquire(timeout=5):
            time.sleep(1)
            continue
        try:
            sample=MONITOR.tick()
            try:AUTO_BACKUP.observe(sample)
            except Exception:AUTO_BACKUP.fail()
        except Exception:
            try:AUTO_BACKUP.observe(None)
            except Exception:AUTO_BACKUP.fail()
            # Do not log raw configuration, SIP trace or credentials.
            MONITOR.defer(time.monotonic())
            MONITOR.last_check=int(time.time())
            MONITOR.reachable=MONITOR.registered=MONITOR.total=None
            if MONITOR.valid:
                try:MONITOR.report("error","Contrôle SIP impossible : aucune réparation automatique.")
                except Exception:pass
        finally:
            LOCK.release()
        time.sleep(MONITOR_INTERVAL)

def box_name():
    try: return valid_name(json.loads(BOX_INFO.read_text())["name"])
    except (OSError,ValueError,TypeError,KeyError): return socket.gethostname()

def valid_name(value):
    if not isinstance(value,str): raise ValueError("Nom de boîtier incorrect.")
    name=value.strip()
    if not 1<=len(name)<=64 or any(ord(x)<32 or ord(x)==127 for x in name):
        raise ValueError("Le nom doit contenir 1 à 64 caractères imprimables.")
    return name

def set_name(value):
    atomic(BOX_INFO,json.dumps({"name":valid_name(value)},ensure_ascii=False))

def hardware():
    global CPU_SAMPLE
    h={"name":box_name(),"hostname":socket.gethostname(),"uptime":None,"cpu_pct":None,
       "ram_total":None,"ram_used":None,"disk_total":None,"disk_used":None,"temperature":None,"addresses":[]}
    try: h["uptime"]=int(float(Path("/proc/uptime").read_text().split()[0]))
    except (OSError,ValueError,IndexError): pass
    try:
        vals=list(map(int,Path("/proc/stat").read_text().splitlines()[0].split()[1:9]))
        idle=vals[3]+vals[4]; total=sum(vals); now=time.monotonic()
        if CPU_SAMPLE and now-CPU_SAMPLE[2]>=1 and total>CPU_SAMPLE[0]:
            h["cpu_pct"]=round(max(0,min(100,100*(1-(idle-CPU_SAMPLE[1])/(total-CPU_SAMPLE[0])))),1)
        if CPU_SAMPLE is None or now-CPU_SAMPLE[2]>=1: CPU_SAMPLE=(total,idle,now)
    except (OSError,ValueError,IndexError): pass
    try:
        m=dict((a[0].rstrip(":"),int(a[1])) for line in Path("/proc/meminfo").read_text().splitlines()
               if len(a:=line.split())>=2 and a[1].isdigit())
        h["ram_total"]=round(m["MemTotal"]/1024);h["ram_used"]=round((m["MemTotal"]-m["MemAvailable"])/1024)
    except (OSError,ValueError,KeyError): pass
    try:
        disk=shutil.disk_usage("/")
        h["disk_total"]=round(disk.total/1073741824,2);h["disk_used"]=round(disk.used/1073741824,2)
    except OSError: pass
    for zone in Path("/sys/class/thermal").glob("thermal_zone*"):
        try:
            kind=(zone/"type").read_text().strip().lower()
            if "cpu" in kind or "soc" in kind or "x86_pkg" in kind:
                temp=float((zone/"temp").read_text())/1000
                if -20<temp<150: h["temperature"]=round(temp,1);break
        except (OSError,ValueError): pass
    try:
        raw=subprocess.run(["ip","-j","-4","addr","show","scope","global"],capture_output=True,text=True,timeout=3,check=True)
        for link in json.loads(raw.stdout):
            for a in link.get("addr_info",[]):
                if a.get("family")=="inet": h["addresses"].append(f"{link['ifname']} · {a['local']}/{a['prefixlen']}")
    except (OSError,ValueError,KeyError,subprocess.SubprocessError): pass
    return h

def ip_json(*args):
    try:
        result=subprocess.run(["ip","-j",*args],capture_output=True,text=True,check=True,timeout=3)
        values=json.loads(result.stdout)
        return values if isinstance(values,list) else []
    except (OSError,ValueError,subprocess.SubprocessError): return []

# Read-only diagnostic independent of the SIP repair decisions.
CONNECTIVITY_CONF=STATE/"connectivity.json"
CONNECTIVITY_INTERVAL=60
CONNECTIVITY_STALE=160
INTERNET_TARGETS=(("connectivitycheck.gstatic.com","/generate_204","204"),
                  ("www.cloudflare.com","/","web"))
# Run each probe in a bounded child: getaddrinfo() may otherwise outlive a
# socket timeout during DNS failure. No proxies, redirects, cookies or VTO data.
INTERNET_PROBE_CODE=r"""
import http.client,ssl,sys
host,path,kind=sys.argv[1:]
connection=None
try:
    context=ssl.create_default_context()
    context.minimum_version=ssl.TLSVersion.TLSv1_2
    connection=http.client.HTTPSConnection(host,443,timeout=4,context=context)
    connection.request("HEAD",path,headers={"Connection":"close","User-Agent":"RaSIP-connectivity/1"})
    response=connection.getresponse()
    status=response.status
    valid=status==204 if kind=="204" else 200<=status<400
    print("ok" if valid else "limited")
except (OSError,ValueError,http.client.HTTPException):
    print("unconfirmed")
finally:
    if connection is not None:connection.close()
"""

def internet_probe(target):
    try:
        # timeout covers DNS resolution, TLS and HTTP together; no response body.
        result=subprocess.run([sys.executable,"-I","-c",INTERNET_PROBE_CODE,*target],
            capture_output=True,text=True,timeout=8,check=True)
        status=result.stdout.strip()
        return status if status in ("ok","limited","unconfirmed") else "unconfirmed"
    except (OSError,subprocess.SubprocessError,UnicodeError):
        return "unconfirmed"

def internet_diagnostic(allowed):
    limited=False
    for target in INTERNET_TARGETS:
        if not allowed():return "disabled",None
        result=internet_probe(target)
        if result=="ok":return "ok",target[0]
        if result=="limited":limited=True
    return ("limited" if limited else "unconfirmed"),None

def local_diagnostic(target):
    # A configured interface and route prove only local readiness, not that
    # packets actually reach the VTO. The TCP probe is displayed separately.
    result={"local":"unknown","interface":None,"address":None}
    routes=ip_json("-4","route","get",target)
    if not routes:return result
    route=routes[0]
    dev=route.get("dev")
    if route.get("type","unicast")!="unicast" or not isinstance(dev,str) or not re.fullmatch(r"[a-zA-Z0-9_.:-]{1,32}",dev) or dev=="lo":
        return result
    result["interface"]=dev
    links=ip_json("address","show","dev",dev)
    link=next((x for x in links if x.get("ifname")==dev),None)
    if not link:return result
    flags=link.get("flags",[])
    operstate=link.get("operstate")
    if "UP" not in flags or operstate in ("DOWN","LOWERLAYERDOWN","DORMANT","NOTPRESENT") or "linkdown" in route.get("flags",[]):
        result["local"]="down"
        return result
    candidates=[]
    for a in link.get("addr_info",[]):
        if a.get("family")=="inet" and a.get("scope")=="global":
            try:candidates.append(str(ipaddress.IPv4Interface(f"{a['local']}/{a['prefixlen']}").ip))
            except (KeyError,ValueError,TypeError):pass
    src=route.get("prefsrc") or route.get("src")
    if src in candidates:result["address"]=src
    elif candidates and not src:result["address"]=candidates[0]
    if result["address"] and ("LOWER_UP" in flags or operstate=="UP"):
        result["local"]="ready"
    return result

class ConnectivityMonitor:
    def __init__(self):
        self.lock=threading.Lock()
        self.wake=threading.Event()
        self.enabled=True
        self.valid=True
        self.generation=0
        self.local_sample=None
        self.internet_sample=None
        self.internet_checked=None
        self.local_checked=None
        self.requested_target=None

    def request_target(self,target):
        with self.lock:
            if target and target!=self.requested_target:
                self.requested_target=target
                if not self.local_sample or self.local_sample["target"]!=target:
                    self.wake.set()

    def load(self):
        try:
            if CONNECTIVITY_CONF.stat().st_size>4096:raise ValueError
            d=json.loads(CONNECTIVITY_CONF.read_text())
            if not isinstance(d,dict) or type(d.get("enabled")) is not bool:raise ValueError
            self.enabled=d["enabled"]
        except FileNotFoundError:
            pass
        except (OSError,ValueError,TypeError,UnicodeError):
            self.enabled=False
            self.valid=False

    def allowed(self,generation):
        with self.lock:
            return self.valid and self.enabled and self.generation==generation

    def set_enabled(self,data):
        if not isinstance(data,dict) or type(data.get("enabled")) is not bool:
            raise ValueError("Choisissez un mode de diagnostic valide.")
        with self.lock:
            if not self.valid:raise RuntimeError("Réglage du diagnostic illisible : vérifiez le stockage.")
            if data["enabled"]!=self.enabled:
                # A failed write does not leave a different setting in memory.
                try:atomic(CONNECTIVITY_CONF,json.dumps({"enabled":data["enabled"]}))
                except OSError:raise RuntimeError("Impossible d'enregistrer le réglage Internet.") from None
                self.enabled=data["enabled"]
                self.generation+=1
                self.internet_sample=None
                self.internet_checked=None
                self.wake.set()

    def sample(self):
        target=None
        # Do not keep the SIP lock during any network probe.
        try:target=setup_settings(config(CFG.read_text()))["ip"]
        except (OSError,ValueError,configparser.Error,UnicodeError):pass
        if target:
            with self.lock:self.requested_target=target
            try:local=local_diagnostic(target)
            except Exception:local={"local":"unknown","interface":None,"address":None}
            try:reachable=vto_reachable(target)
            except (OSError,ValueError):reachable=None
            with self.lock:
                self.local_sample={"target":target,**local,"vto":reachable,"time":int(time.time())}
                self.local_checked=time.monotonic()
        with self.lock:
            generation=self.generation
            enabled=self.enabled and self.valid
        if enabled:
            result,endpoint=internet_diagnostic(lambda:self.allowed(generation))
            with self.lock:
                if self.enabled and self.valid and self.generation==generation:
                    self.internet_sample={"status":result,"endpoint":endpoint,"time":int(time.time())}
                    self.internet_checked=time.monotonic()

    def snapshot(self,target):
        with self.lock:
            now=time.monotonic()
            local=self.local_sample
            if (not local or local["target"]!=target or self.local_checked is None
                    or now-self.local_checked>CONNECTIVITY_STALE):
                local={"target":target,"local":"unknown","vto":None,"interface":None,"address":None,"time":None}
            if not self.enabled or not self.valid:
                internet={"status":"disabled","endpoint":None,"time":None}
            elif not self.internet_sample or self.internet_checked is None or now-self.internet_checked>CONNECTIVITY_STALE:
                internet={"status":"unknown","endpoint":None,"time":None}
            else:internet=self.internet_sample
            return {"enabled":self.enabled and self.valid,"valid":self.valid,"local":dict(local),"internet":dict(internet)}

CONNECTIVITY=ConnectivityMonitor()

def connectivity_worker():
    while True:
        CONNECTIVITY.wake.clear()
        started=time.monotonic()
        try:CONNECTIVITY.sample()
        except Exception:
            # Never log response bodies, network credentials or external data.
            pass
        with CONNECTIVITY.lock:
            pending=CONNECTIVITY.requested_target and (not CONNECTIVITY.local_sample or CONNECTIVITY.local_sample["target"]!=CONNECTIVITY.requested_target)
        CONNECTIVITY.wake.wait(1 if pending else max(1,CONNECTIVITY_INTERVAL-(time.monotonic()-started)))

def ifupdown_mode(interface):
    paths=[Path("/etc/network/interfaces")]
    directory=Path("/etc/network/interfaces.d")
    try: paths.extend(p for p in directory.iterdir() if re.fullmatch(r"[a-zA-Z0-9_-]+",p.name) and p.is_file())
    except OSError: pass
    methods=set()
    for path in paths:
        try:
            if path.stat().st_size>131072: continue
            for line in path.read_text().splitlines():
                parts=line.split("#",1)[0].split()
                if len(parts)>=4 and parts[:3]==["iface",interface,"inet"]:
                    methods.add(parts[3].lower())
        except (OSError,UnicodeError): continue
    return next(iter(methods)) if len(methods)==1 else ""

def network_info(vto_ip):
    """Lecture passive des adresses, de la route vers le VTO et du mode réseau."""
    devices=[d for d in ip_json("address","show") if d.get("ifname") and d.get("ifname")!="lo"]
    routes=ip_json("-4","route","show","default")
    to_vto=ip_json("-4","route","get",vto_ip) if vto_ip else []
    preferred=to_vto[0] if to_vto else {}
    default=next(iter(sorted((r for r in routes if r.get("dev")),key=lambda r:r.get("metric",0))),{})
    interface=preferred.get("dev") or default.get("dev")
    chosen=next((d for d in devices if d.get("ifname")==interface),None)
    if chosen is None:
        chosen=next((d for d in devices if any(a.get("family")=="inet" and a.get("scope")=="global" for a in d.get("addr_info",[]))),{})
        interface=chosen.get("ifname","")
    default=next(iter(sorted((r for r in routes if r.get("dev")==interface),key=lambda r:r.get("metric",0))),{})
    addresses=[]
    for a in chosen.get("addr_info",[]):
        if a.get("family")!="inet" or a.get("scope")!="global": continue
        try:
            ip=ipaddress.IPv4Interface(f"{a['local']}/{a['prefixlen']}")
            addresses.append({"ip":str(ip.ip),"prefix":ip.network.prefixlen,"mask":str(ip.netmask),"cidr":str(ip),"dynamic":a.get("dynamic") is True})
        except (KeyError,ValueError): continue
    primary=next((a for a in addresses if a["ip"]==preferred.get("prefsrc")),None)
    if primary is None: primary=next((a for a in addresses if a["ip"]==default.get("prefsrc")),None)
    if primary is None: primary=addresses[0] if addresses else {}
    try:
        result=subprocess.run([SYSCTL,"is-active","NetworkManager","systemd-networkd","networking"],capture_output=True,text=True,timeout=3)
        active=dict(zip(("NetworkManager","systemd-networkd","ifupdown"),result.stdout.splitlines()))
    except (OSError,subprocess.SubprocessError): active={}
    configured=ifupdown_mode(interface) if interface and active.get("ifupdown")=="active" else ""
    backend="ifupdown" if configured else next((b for b in ("NetworkManager","systemd-networkd","ifupdown") if active.get(b)=="active"),"Non détecté")
    mode="DHCP" if configured=="dhcp" else "IP fixe" if configured=="static" else "Non déterminé"
    if mode=="Non déterminé" and (primary.get("dynamic") or default.get("protocol")=="dhcp"):
        mode="DHCP (détecté)"
    dns=[]
    try:
        for line in Path("/etc/resolv.conf").read_text().splitlines():
            parts=line.split("#",1)[0].split()
            if len(parts)>=2 and parts[0]=="nameserver":
                try: ipaddress.ip_address(parts[1])
                except ValueError: continue
                if parts[1] not in dns:dns.append(parts[1])
    except (OSError,UnicodeError): pass
    mac=chosen.get("address","")
    if not isinstance(mac,str) or not re.fullmatch(r"[a-fA-F0-9]{2}(?::[a-fA-F0-9]{2}){5}",mac):mac=""
    try: lan=str(ipaddress.IPv4Interface(json.loads(LAN_CONF.read_text())["interface"]))
    except (OSError,ValueError,TypeError,KeyError): lan=""
    discovery=None
    try:
        plan=discovery_plan()
        if plan:
            address=discovery_address(plan)
            discovery={"hostname":plan["hostname"],"device":plan["device"],
                       "url":f"https://{plan['hostname']}:{TLS_PORT}",
                       "address":str(address) if address else None}
    except (OSError,ValueError,TypeError,KeyError): pass
    control=network_control()
    if control.get("available") and control.get("configured",{}).get("mode")=="static" and discovery and discovery["device"]==interface:
        mode="IP fixe (dhcpcd)"
    if control.get("status")=="awaiting" and discovery and discovery["device"]==interface:
        mode="IP fixe (en test)" if control.get("desired",{}).get("mode")=="static" else "DHCP (en test)"
    return {"interface":interface or None,"mode":mode,"backend":backend,"ip":primary.get("ip"),
            "prefix":primary.get("prefix"),"mask":primary.get("mask"),"addresses":[a["cidr"] for a in addresses],
            "gateway":default.get("gateway"),"dns":dns,"mac":mac.upper() or None,"lan":lan or None,
            "lan_matches":any(a["cidr"]==lan for a in addresses) if lan else None,
            "discovery":discovery,"control":control}

def network_control():
    try:
        state=json.loads(NET_STATUS.read_text())
        state["available"]=True
        queued=NET_REQUEST.exists() or network_action_running()
        state["action_running"]=queued
        state["pending"]=(NET_ROOT/"pending.json").exists() or queued
        if state["pending"] and state.get("status") not in ("applying","awaiting","rollingback"):
            state["status"]="queued"
            state["message"]="Demande réseau envoyée."
        if isinstance(state.get("deadline"),(float,int)):
            state["remaining"]=max(0,int(state["deadline"]-time.time()))
        return state
    except (OSError,ValueError,TypeError):
        return {"available":False,"status":"unavailable","pending":False,"message":"Module réseau à activer une première fois par SSH."}

def network_action_running():
    if not NET_STATUS.is_file():return False
    try:
        result=subprocess.run([SYSCTL,"show",NET_ACTION,"--property=ActiveState","--value"],capture_output=True,text=True,check=True,timeout=3)
        return result.stdout.strip() not in ("inactive","failed")
    except (OSError,subprocess.SubprocessError):return True

def network_busy():
    return (NET_ROOT/"pending.json").exists() or NET_REQUEST.exists() or network_action_running()

def queue_network(data,host,local_ip,scheme):
    if not isinstance(data,dict):raise ValueError("Requête réseau incorrecte.")
    if not network_control()["available"]:raise ValueError("Module réseau non installé.")
    plan=discovery_plan()
    if not plan:raise ValueError("Active d'abord l'accès HTTPS par nom.")
    action=data.get("action")
    if action not in ("apply","confirm","cancel"):raise ValueError("Action réseau incorrecte.")
    if action!="cancel" and (scheme!="https" or host!=f"{plan['hostname']}:{TLS_PORT}"):
        raise ValueError(f"Ouvre https://{plan['hostname']}:{TLS_PORT} pour modifier ou confirmer le réseau.")
    if action=="apply" and network_busy():raise ValueError("Un changement réseau est déjà en cours.")
    if action!="apply" and not (NET_ROOT/"pending.json").exists():raise ValueError("Aucune modification réseau en attente.")
    pw=data.get("admin_password")
    if not isinstance(pw,str) or not 1<=len(pw)<=512:raise ValueError("Mot de passe InterLink requis.")
    auth=json.loads(CREDENTIALS.read_text())
    digest=hashlib.pbkdf2_hmac("sha256",pw.encode(),bytes.fromhex(auth["salt"]),auth["rounds"]).hex()
    if not hmac.compare_digest(digest,auth["hash"]):raise ValueError("Mot de passe InterLink incorrect.")
    r=subprocess.run([SYSCTL,"show",NET_ACTION,"--property=ActiveState","--value"],capture_output=True,text=True,check=True,timeout=5)
    if r.stdout.strip() not in ("inactive","failed") or NET_REQUEST.exists():raise ValueError("Une action réseau est déjà en cours.")
    req={"action":action,"admin_password":pw,"host":plan["hostname"] if host==f"{plan['hostname']}:{TLS_PORT}" and scheme=="https" else "",
         "local_ip":local_ip,"vto_ip":extract(config(CFG.read_text()))["ip"]}
    if action=="apply":
        if data.get("mode") not in ("dhcp","static"):raise ValueError("Mode réseau incorrect.")
        req["mode"]=data["mode"]
        if req["mode"]=="static":
            for key in ("ip","mask","gateway"):
                if not isinstance(data.get(key),str) or not 1<=len(data[key])<=32:raise ValueError("Paramètres IPv4 incomplets.")
                req[key]=data[key]
            dns=data.get("dns")
            if not isinstance(dns,list) or not 1<=len(dns)<=2 or any(not isinstance(i,str) or not 1<=len(i)<=15 for i in dns):raise ValueError("Renseignez un ou deux DNS IPv4.")
            req["dns"]=dns
    else:
        if not isinstance(data.get("id"),str) or not re.fullmatch(r"[a-f0-9]{32}",data["id"]):raise ValueError("Opération réseau inconnue.")
        req["id"]=data["id"]
    atomic(NET_REQUEST,json.dumps(req))
    try:
        subprocess.run(["/usr/bin/sudo","-n",SYSCTL,"--no-block","start",NET_ACTION],check=True,timeout=8,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
    except Exception:
        NET_REQUEST.unlink(missing_ok=True)
        raise RuntimeError("Module réseau indisponible.")
    return {"queued":True}

def passphrase(value):
    if not isinstance(value,str) or not 12<=len(value)<=128 or any(ord(x)<32 or ord(x)==127 for x in value):
        raise ValueError("Phrase secrète de sauvegarde : 12 à 128 caractères, sans retour à la ligne.")
    return value

def b64(data): return base64.b64encode(data).decode("ascii")

def openssl_crypt(data,secret,decrypt=False):
    # Password via a dedicated inherited pipe, never in the command line or environment.
    if not Path("/usr/bin/openssl").is_file(): raise ValueError("OpenSSL est nécessaire pour les sauvegardes.")
    rd,wr=os.pipe()
    try:
        with os.fdopen(wr,"wb") as w: w.write(secret.encode()+b"\n")
        args=["/usr/bin/openssl","enc","-aes-256-cbc","-salt","-pbkdf2","-iter","200000","-md","sha256","-pass",f"fd:{rd}"]
        if decrypt: args.append("-d")
        r=subprocess.run(args,input=data,capture_output=True,pass_fds=(rd,),timeout=30)
        if r.returncode: raise ValueError("Impossible de traiter la sauvegarde chiffrée.")
        return r.stdout
    finally: os.close(rd)

def encrypt_backup(payload,secret):
    secret=passphrase(secret); salt=secrets.token_bytes(32)
    ciphertext=openssl_crypt(json.dumps(payload,ensure_ascii=False,separators=(",",":")).encode(),secret)
    mac_key=hashlib.pbkdf2_hmac("sha256",secret.encode(),salt,200000)
    mac=hmac.new(mac_key,b"VTO-ADMIN-BACKUP-1\0"+salt+ciphertext,hashlib.sha256).digest()
    return {"format":"VTO-ADMIN-BACKUP-1","salt":b64(salt),"ciphertext":b64(ciphertext),"hmac":b64(mac)}

def decrypt_backup(envelope,secret):
    secret=passphrase(secret)
    try:
        if isinstance(envelope,dict) and envelope.get("format")==AUTO_FORMAT:
            salt,_,_,_,_,_=auto_fields(envelope)
            return auto_decode(envelope,auto_derive(secret,salt),salt)
        if not isinstance(envelope,dict) or envelope.get("format")!="VTO-ADMIN-BACKUP-1": raise ValueError
        salt=base64.b64decode(envelope["salt"],validate=True)
        enc=base64.b64decode(envelope["ciphertext"],validate=True)
        mac=base64.b64decode(envelope["hmac"],validate=True)
        if len(salt)!=32 or len(mac)!=32 or not 16<=len(enc)<=24000: raise ValueError
        mac_key=hashlib.pbkdf2_hmac("sha256",secret.encode(),salt,200000)
        expected=hmac.new(mac_key,b"VTO-ADMIN-BACKUP-1\0"+salt+enc,hashlib.sha256).digest()
        if not hmac.compare_digest(mac,expected): raise ValueError
        if not enc.startswith(b"Salted__") or len(enc)%16 not in (0,8):raise ValueError
        n=8 if len(enc)%16==0 else 16
        if len(enc)<8+n+16:raise ValueError
        material=hashlib.pbkdf2_hmac("sha256",secret.encode(),enc[8:8+n],200000,48)
        return json.loads(aes_cbc(enc[8+n:],material[:32],material[32:],decrypt=True))
    except (KeyError,TypeError,ValueError,UnicodeError):
        raise ValueError("Sauvegarde invalide, altérée ou phrase secrète incorrecte.") from None

def backup_payload(raw):
    c=config(raw); e=extract(c)
    auth={c[s].get("username"):dict(c[s]) for s in sections(c,"auth_info")}
    rooms=[]
    for r in e["rooms"]:
        number=r["room"]; a=auth.get(number,{})
        if a.get("realm")!="VDP" or a.get("algorithm","MD5").upper()!="MD5":
            raise ValueError("Authentification non standard : sauvegarde SIP non prise en charge.")
        ha1=a.get("ha1","")
        if not ha1 and a.get("passwd"):
            ha1=hashlib.md5(f"{number}:VDP:{a['passwd']}".encode(),usedforsecurity=False).hexdigest()
        if not re.fullmatch(r"[a-fA-F0-9]{32}",ha1): raise ValueError(f"Identifiant SIP non sauvegardable : chambre {number}.")
        rooms.append({"room":number,"ha1":ha1.lower()})
    return {"version":1,"name":box_name(),"ip":e["ip"],"port":e["port"],"rooms":rooms}

def import_payload(payload):
    if not isinstance(payload,dict) or payload.get("version")!=1: raise ValueError("Format de configuration non pris en charge.")
    name=valid_name(payload.get("name")); ip,port,rows=validate(payload)
    auth={}
    for row,(number,_) in zip(payload["rooms"],rows):
        ha1=row.get("ha1")
        if not isinstance(ha1,str) or not re.fullmatch(r"[a-fA-F0-9]{32}",ha1): raise ValueError("Identifiant SIP non valide.")
        auth[number]={"username":number,"ha1":ha1.lower(),"realm":"VDP","domain":number,"algorithm":"MD5"}
    data={"ip":ip,"port":port,"rooms":[{"room":number} for number,_ in rows]}
    return name,data,auth

# Automatic portable recovery snapshots. No SIP mutations and no VTO RPCs.
# The same unprivileged service already has access to the SIP authentication
# material. Only phrase-derived keys (not the phrase) are kept on its private root FS.
AUTO_FORMAT="RASIP-AUTO-BACKUP-1"
AUTO_ROUNDS=200000
AUTO_STABLE=180
CARD_FORMAT="RASIP-CARD-BACKUP-1"
LEGACY_DIR=STATE/"rasip-recovery"
LEGACY_PROFILE=STATE/"sauvegarde-auto-cle.json"
LEGACY_SLOTS=("rasip-auto-1.vto.json","rasip-auto-2.vto.json")
AUTO_DIR=STATE/"rasip-card-recovery"
AUTO_PROFILE=AUTO_DIR/"profile.json"
AUTO_SLOTS=("rasip-card-1.vto.json","rasip-card-2.vto.json")
AUTO_MIRROR_STATUS=Path("/run/rasip-recovery/card-mirror.json")

def auto_derive(secret,salt):
    return hashlib.pbkdf2_hmac("sha256",passphrase(secret).encode(),salt,AUTO_ROUNDS,64)

def auto_header(salt,iv,generation,created,ciphertext,fmt=AUTO_FORMAT):
    if fmt not in (AUTO_FORMAT,CARD_FORMAT):raise ValueError
    return fmt.encode("ascii")+b"\0"+salt+iv+struct.pack(">QQ",generation,created)+ciphertext

def aes_cbc(data,key,iv,decrypt=False):
    from cryptography.hazmat.primitives.ciphers import Cipher,algorithms,modes
    from cryptography.hazmat.primitives import padding
    cipher=Cipher(algorithms.AES(key),modes.CBC(iv))
    if decrypt:
        operation=cipher.decryptor(); padded=operation.update(data)+operation.finalize()
        unpad=padding.PKCS7(128).unpadder()
        return unpad.update(padded)+unpad.finalize()
    pad=padding.PKCS7(128).padder(); padded=pad.update(data)+pad.finalize()
    operation=cipher.encryptor();return operation.update(padded)+operation.finalize()

def auto_fields(envelope,fmt=AUTO_FORMAT):
    if not isinstance(envelope,dict) or set(envelope)!={"format","salt","iv","generation","created","ciphertext","hmac"} or envelope["format"]!=fmt:raise ValueError
    salt=base64.b64decode(envelope["salt"],validate=True)
    iv=base64.b64decode(envelope["iv"],validate=True)
    enc=base64.b64decode(envelope["ciphertext"],validate=True)
    mac=base64.b64decode(envelope["hmac"],validate=True)
    generation,created=envelope["generation"],envelope["created"]
    if len(salt)!=32 or len(iv)!=16 or len(mac)!=32 or not 16<=len(enc)<=24000 or len(enc)%16:raise ValueError
    if type(generation) is not int or not 1<=generation<=2147483647 or type(created) is not int or not 0<=created<4102444800:raise ValueError
    return salt,iv,generation,created,enc,mac

def auto_encode(payload,salt,keys,generation,created,fmt=AUTO_FORMAT):
    import_payload(payload)
    iv=secrets.token_bytes(16)
    enc=aes_cbc(json.dumps(payload,ensure_ascii=False,separators=(",",":"),sort_keys=True).encode(),keys[:32],iv)
    mac=hmac.new(keys[32:],auto_header(salt,iv,generation,created,enc,fmt),hashlib.sha256).digest()
    return {"format":fmt,"salt":b64(salt),"iv":b64(iv),"generation":generation,"created":created,"ciphertext":b64(enc),"hmac":b64(mac)}

def auto_decode(envelope,keys,expected_salt=None,fmt=AUTO_FORMAT):
    salt,iv,generation,created,enc,mac=auto_fields(envelope,fmt)
    if expected_salt is not None and not hmac.compare_digest(salt,expected_salt):raise ValueError
    if not hmac.compare_digest(mac,hmac.new(keys[32:],auto_header(salt,iv,generation,created,enc,fmt),hashlib.sha256).digest()):raise ValueError
    payload=json.loads(aes_cbc(enc,keys[:32],iv,decrypt=True))
    import_payload(payload)
    return payload

def auto_private_file(path,limit):
    # The profile and local slots are private, ordinary files, never symlinks.
    fd=os.open(path,os.O_RDONLY|os.O_NOFOLLOW|os.O_NONBLOCK)
    with os.fdopen(fd,"rb") as f:
        st=os.fstat(f.fileno())
        if not stat.S_ISREG(st.st_mode) or st.st_uid!=os.getuid() or st.st_mode&0o077 or st.st_nlink!=1 or not 1<=st.st_size<=limit:raise ValueError
        data=f.read(limit+1)
        if len(data)!=st.st_size:raise ValueError
    return json.loads(data)

def auto_directory(path=None):
    path=AUTO_DIR if path is None else path
    st=path.lstat()
    if not stat.S_ISDIR(st.st_mode) or st.st_uid!=os.getuid() or st.st_mode&0o077:raise ValueError

def profile_read(path,fmt):
    d=auto_private_file(path,2048)
    expected={"format","enabled","salt","keys"}|({"mirror_authorized"} if fmt==CARD_FORMAT else set())
    if not isinstance(d,dict) or set(d)!=expected or d["format"]!=fmt or type(d["enabled"]) is not bool:raise ValueError
    if fmt==CARD_FORMAT and type(d["mirror_authorized"]) is not bool:raise ValueError
    salt=base64.b64decode(d["salt"],validate=True);keys=base64.b64decode(d["keys"],validate=True)
    if len(salt)!=32 or len(keys)!=64:raise ValueError
    return d,salt,keys

def auto_profile():
    auto_directory()
    return profile_read(AUTO_PROFILE,CARD_FORMAT)

def read_generation_set(directory,names,salt,keys,fmt):
    existing=[]
    for index,name in enumerate(names):
        try:e=auto_private_file(directory/name,40000)
        except FileNotFoundError:continue
        payload=auto_decode(e,keys,salt,fmt)
        existing.append((index,e,payload))
    existing.sort(key=lambda x:x[1]["generation"],reverse=True)
    if len(existing)==2 and existing[0][1]["generation"]==existing[1][1]["generation"]:raise ValueError
    return existing

def read_legacy():
    if not LEGACY_PROFILE.exists() and not LEGACY_PROFILE.is_symlink():
        if LEGACY_DIR.is_symlink() or any((LEGACY_DIR/x).exists() or (LEGACY_DIR/x).is_symlink() for x in LEGACY_SLOTS):raise ValueError
        return None,[]
    d,salt,keys=profile_read(LEGACY_PROFILE,AUTO_FORMAT)
    auto_directory(LEGACY_DIR)
    return d,read_generation_set(LEGACY_DIR,LEGACY_SLOTS,salt,keys,AUTO_FORMAT)

def card_create(legacy,authorize):
    # Staging is private and on the same filesystem. A failure before publish
    # never modifies the previous profile or files. No plaintext on disk.
    if AUTO_DIR.exists() or AUTO_DIR.is_symlink():raise ValueError
    STATE.mkdir(mode=0o700,parents=True,exist_ok=True)
    auto_directory(STATE)
    salt=secrets.token_bytes(32);keys=secrets.token_bytes(64)
    profile={"format":CARD_FORMAT,"enabled":True,"mirror_authorized":authorize,"salt":b64(salt),"keys":b64(keys)}
    with tempfile.TemporaryDirectory(prefix=".rasip-card-stage-",dir=STATE) as tmp:
        staged=Path(tmp)/"data";staged.mkdir(mode=0o700)
        atomic(staged/"profile.json",json.dumps(profile,separators=(",",":")))
        for index,e,p in legacy:
            new=auto_encode(p,salt,keys,e["generation"],e["created"],CARD_FORMAT)
            atomic(staged/AUTO_SLOTS[index],json.dumps(new,separators=(",",":")))
        verified=read_generation_set(staged,AUTO_SLOTS,salt,keys,CARD_FORMAT)
        if [(i,e["generation"],e["created"],p) for i,e,p in verified]!=[(i,e["generation"],e["created"],p) for i,e,p in legacy]:raise ValueError
        if AUTO_DIR.exists() or AUTO_DIR.is_symlink():raise ValueError
        os.rename(staged,AUTO_DIR)
        fd=os.open(STATE,os.O_DIRECTORY|os.O_NOFOLLOW)
        try:os.fsync(fd)
        finally:os.close(fd)
    return profile,salt,keys

def auto_payload(raw):
    c=config(raw); names=[c[s].get("username") for s in sections(c,"auth_info")]
    payload=backup_payload(raw)
    rooms={r["room"] for r in payload["rooms"]}
    if len(names)!=len(set(names)) or set(names)!=rooms:raise ValueError
    import_payload(payload)
    return payload

class AutomaticBackup:
    def __init__(self):
        self.profile=None
        self.legacy=False
        self.salt=None
        self.keys=None
        self.slots=[]
        self.valid=True
        self.message="Sauvegarde automatique non activée."
        self.candidate=None
        self.since=None
        self.last_sample=None
        self.elapsed=0
        self.state="off"
        self.resume_note=""

    def reset_observation(self):
        self.candidate=self.since=self.last_sample=None;self.elapsed=0

    def load(self):
        self.reset_observation()
        self.slots=[]
        try:
            if AUTO_DIR.exists() or AUTO_DIR.is_symlink():
                self.profile,self.salt,self.keys=auto_profile()
                self.read_slots()
                self.state="waiting" if self.profile["enabled"] else "paused"
                self.message="Attente des inscriptions SIP." if self.profile["enabled"] else "Sauvegarde automatique en pause. Les fichiers sont conservés."
            else:
                old,self.slots=read_legacy()
                self.legacy=old is not None
                if self.legacy:
                    self.state="migration"
                    self.message="Générations 0.19.0 conservées. Active le nouveau mode carte sans ancienne phrase pour les migrer."
                else:self.state="off";self.message="Sauvegarde automatique non activée."
        except Exception:self.fail()

    def fail(self):
        self.valid=False;self.reset_observation();self.state="error"
        self.message="Sauvegarde automatique bloquée : fichiers ou stockage non confirmés. Aucune sauvegarde existante n’est volontairement remplacée."

    def read_slots(self):
        if self.legacy and not self.profile:
            old,slots=read_legacy()
            if old is None:raise ValueError
            self.slots=slots
        else:
            auto_directory()
            self.slots=read_generation_set(AUTO_DIR,AUTO_SLOTS,self.salt,self.keys,CARD_FORMAT)

    def snapshot(self):
        def info(i):
            if len(self.slots)<=i:return None
            _,e,p=self.slots[i]
            return {"generation":e["generation"],"created":e["created"],"rooms":len(p["rooms"])}
        mirror={"state":"unavailable","message":"Partition de secours Windows ou module de copie non disponible."}
        try:
            if AUTO_MIRROR_STATUS.stat().st_size>2048:raise ValueError
            d=json.loads(AUTO_MIRROR_STATUS.read_text())
            if not isinstance(d,dict):raise ValueError
            if d.get("state") in ("synced","waiting","paused","unavailable","error") and type(d.get("time")) is int and 0<=time.time()-d["time"]<240:
                mirror={"state":d["state"],"message":{"synced":"Copie sur partition FAT vérifiée.","waiting":"En attente d’une sauvegarde validée.","paused":"Copie sur carte en pause.","unavailable":"Partition microSD compatible non confirmée.","error":"Copie FAT bloquée : vérifier le stockage. Les sauvegardes Linux sont indépendantes."}[d["state"]]}
                if d.get("state")=="synced" and type(d.get("generation")) is int:mirror["generation"]=d["generation"]
        except (OSError,ValueError,TypeError,KeyError):pass
        authorized=bool(self.profile and self.profile["mirror_authorized"])
        if not authorized:mirror={"state":"disabled","message":"Copie avec clé physique non autorisée. Les fichiers restent sur Linux."}
        return {"configured":self.profile is not None,"legacy":self.legacy,"mirror_authorized":authorized,"enabled":bool(self.profile and self.profile["enabled"] and self.valid),"valid":self.valid,"state":self.state,"message":self.message,"elapsed":self.elapsed,"required":AUTO_STABLE,"latest":info(0),"previous":info(1),"mirror":mirror}

    def change(self,data):
        if not self.valid:raise ValueError("Sauvegardes bloquées : aucune clé ne sera remplacée.")
        if not isinstance(data,dict):raise ValueError("Demande de sauvegarde incorrecte.")
        if recovery_public():raise ValueError("Finalise la reprise SIP avant de modifier les sauvegardes.")
        action=data.get("action")
        if action not in ("enable","pause","authorize_mirror"):raise ValueError("Action de sauvegarde inconnue.")
        if self.profile:
            try:
                d,salt,keys=auto_profile()
                if d!=self.profile or salt!=self.salt or not hmac.compare_digest(keys,self.keys):raise ValueError
                self.read_slots()
            except Exception:
                self.fail();raise ValueError("Sauvegardes locales non confirmées.") from None
        if action=="pause":
            if not self.profile:raise ValueError("Mode carte non configuré.")
            d={**self.profile,"enabled":False}
            atomic(AUTO_PROFILE,json.dumps(d,separators=(",",":")))
            self.profile=d;self.reset_observation();self.state="paused";self.message="Sauvegarde en pause. Les générations restent conservées."
            return self.snapshot()
        if action=="authorize_mirror":
            if not self.profile or data.get("confirm") is not True:raise ValueError("Autorisation explicite requise.")
            # This permission is not represented as a revocable trust guarantee:
            # once copied, a physical key may already have been read.
            d={**self.profile,"mirror_authorized":True}
            atomic(AUTO_PROFILE,json.dumps(d,separators=(",",":")))
            self.profile=d
            return self.snapshot()
        # No password or phrase used to create internal random keys.
        aes_cbc(b"test",b"\x00"*32,b"\x00"*16)
        authorize=data.get("authorize_mirror") is True
        if self.profile:
            d={**self.profile,"enabled":True,"mirror_authorized":self.profile["mirror_authorized"] or authorize}
            atomic(AUTO_PROFILE,json.dumps(d,separators=(",",":")))
            self.profile=d
        else:
            try:
                old,legacy=read_legacy()
                if self.legacy and old is None:raise ValueError
                self.profile,self.salt,self.keys=card_create(legacy,authorize)
                self.legacy=False;self.read_slots()
            except Exception:
                self.fail()
                raise ValueError("Migration non confirmée. Les sauvegardes 0.19.0 d’origine n’ont pas été modifiées.") from None
        self.reset_observation();self.state="waiting";self.message="Sauvegardes carte activées. Attente des contrôles SIP."
        return self.snapshot()

    def observe(self,sample):
        if not self.valid or not self.profile or not self.profile["enabled"]:return
        try:
            d,salt,keys=auto_profile()
            if d!=self.profile or salt!=self.salt or not hmac.compare_digest(keys,self.keys):raise ValueError
        except Exception:
            self.fail();return
        if not sample:
            self.reset_observation();self.resume_note="Reprise du délai : contrôle SIP/VTO non confirmé.";self.state="waiting";self.message="Inscriptions SIP et accès au VTO non confirmés. Sauvegardes précédentes conservées.";return
        raw,svc,states,now=sample
        try:
            payload=auto_payload(raw)
            rooms={r["room"] for r in payload["rooms"]}
            if set(states)!=rooms or any(states.get(x) is not True for x in rooms) or not svc["active"] or not svc["enabled"]:raise ValueError
            signature=(hmac.new(self.keys[32:],json.dumps(payload,ensure_ascii=False,sort_keys=True,separators=(",",":")).encode(),hashlib.sha256).digest(),svc["pid"])
            # Always check the slots before promotion, including after any removal/corruption.
            prior=self.slots[:]
            try:
                self.read_slots()
                if any(not any(x[0]==old[0] and x[1]==old[1] for x in self.slots) for old in prior):raise OSError
            except Exception:
                self.slots=prior
                self.fail();return
            if self.slots and self.slots[0][2]==payload:
                self.resume_note="";self.reset_observation();self.state="saved";self.message="Dernière configuration inscrite déjà sauvegardée. Aucun fichier réécrit.";return
            if self.candidate is not None and self.candidate!=signature:
                self.resume_note="Reprise du délai : configuration ou service SIP modifié."
            elif self.last_sample is not None and (now-self.last_sample>MONITOR_INTERVAL+20 or now<self.last_sample):
                self.resume_note="Reprise du délai : intervalle entre contrôles trop long."
            if self.candidate!=signature or self.last_sample is None or now-self.last_sample>MONITOR_INTERVAL+20 or now<self.last_sample:
                self.candidate=signature;self.since=now
            self.last_sample=now;self.elapsed=min(AUTO_STABLE,max(0,int(now-self.since)))
            self.state="waiting";self.message="Configuration modifiée : attente de trois minutes d’inscriptions SIP stables. Anciennes sauvegardes conservées."+(" "+self.resume_note if self.resume_note else "")
            if now-self.since<AUTO_STABLE:return
            # Recheck the logical configuration and service immediately before writing.
            if network_busy() or update_busy() or recovery_public():self.reset_observation();return
            if auto_payload(CFG.read_text())!=payload or sysinfo()["pid"]!=svc["pid"]:self.reset_observation();return
            generation=self.slots[0][1]["generation"]+1 if self.slots else 1
            index=1-self.slots[0][0] if self.slots else 0
            e=auto_encode(payload,self.salt,self.keys,generation,int(time.time()),CARD_FORMAT)
            auto_directory()
            atomic(AUTO_DIR/AUTO_SLOTS[index],json.dumps(e,separators=(",",":")))
            try:self.read_slots()
            except Exception:self.fail();return
            if not self.slots or self.slots[0][1]!=e:raise OSError
            self.resume_note="";self.reset_observation();self.state="saved";self.message="Configuration SIP validée et sauvegarde chiffrée enregistrée. Test DMSS indépendant."
        except (ValueError,configparser.Error,KeyError,TypeError):
            # A structurally invalid *configuration* must not poison good backups.
            # Invalid slot/key storage is handled separately by the worker.
            self.reset_observation();self.state="waiting";self.message="Configuration SIP non confirmée pour la sauvegarde. Fichiers précédents conservés."
        except Exception:self.fail()

    def download(self,data):
        if not self.valid:raise ValueError("Sauvegarde locale non confirmée.")
        if not isinstance(data,dict) or data.get("which") not in ("latest","previous"):raise ValueError("Choisissez une sauvegarde.")
        try:self.read_slots()
        except Exception:
            self.fail()
            raise ValueError("Sauvegarde locale non confirmée.") from None
        i=0 if data["which"]=="latest" else 1
        if len(self.slots)<=i:raise ValueError("Sauvegarde non disponible.")
        secret=passphrase(data.get("passphrase"))
        confirm=passphrase(data.get("confirmation"))
        if not hmac.compare_digest(secret.encode(),confirm.encode()):raise ValueError("Les phrases secrètes ne correspondent pas.")
        _,e,payload=self.slots[i]
        # Never return the internal envelope or random physical key to a browser.
        salt=secrets.token_bytes(32)
        portable=auto_encode(payload,salt,auto_derive(secret,salt),e["generation"],e["created"])
        return {"backup_file":portable}

AUTO_BACKUP=AutomaticBackup()


def fingerprint(value):
    if not isinstance(value,str): raise ValueError("Empreinte SHA-256 du VTO manquante.")
    value=re.sub(r"[\s:]","",value).upper()
    if not re.fullmatch(r"[A-F0-9]{64}",value):
        raise ValueError("L'empreinte du certificat VTO doit comporter 64 caractères hexadécimaux.")
    return value

def vto_trust(ip):
    try:
        saved=json.loads(VTO_TRUST.read_text())
        if saved["ip"]==ip:
            return {"fingerprint":fingerprint(saved["fingerprint"]),"username":saved["username"]}
    except (OSError,ValueError,TypeError,KeyError): pass
    return {"fingerprint":"","username":"admin"}

def vto_credentials(data,ip):
    if not isinstance(data,dict) or data.get("ip")!=ip:
        raise ValueError("Adresse VTO modifiée. Actualisez la page puis recommencez.")
    ipobj=ipaddress.IPv4Address(ip)
    if not ipobj.is_private or ipobj.is_loopback or ipobj.is_multicast or ipobj.is_unspecified or ipobj.is_link_local:
        raise ValueError("Adresse privée du VTO non valide.")
    pin=fingerprint(data.get("fingerprint"))
    user=data.get("username")
    password=data.get("admin_password")
    if not isinstance(user,str) or not re.fullmatch(r"[a-zA-Z0-9_.-]{1,64}",user):
        raise ValueError("Identifiant administrateur VTO incorrect.")
    token=getattr(VTO_CONTEXT,"token",None)
    key=(ip,pin,user)
    if not password and token:
        with AUTH_LOCK:
            cached=VTO_SESSIONS.get(token)
            if cached and cached[0]==key and token in SESSIONS:password=cached[1]
    if not isinstance(password,str) or not 1<=len(password)<=256 or any(ord(c)<32 or ord(c)==127 for c in password):
        raise ValueError("Saisissez le mot de passe administrateur du VTO.")
    VTO_CONTEXT.candidate=(key,password)
    return pin,user,password

def vto_https_opener(ip,pin,user=None,password=None):
    expected=fingerprint(pin)
    class PinnedConnection(http.client.HTTPSConnection):
        def __init__(self,host,**kwargs):
            context=ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
            context.minimum_version=ssl.TLSVersion.TLSv1_2
            context.check_hostname=False
            context.verify_mode=ssl.CERT_NONE
            kwargs["context"]=context
            super().__init__(host,**kwargs)
        def connect(self):
            super().connect()
            try:
                actual=hashlib.sha256(self.sock.getpeercert(binary_form=True)).hexdigest().upper()
                if not hmac.compare_digest(actual,expected):
                    raise ssl.SSLError("Empreinte VTO différente.")
            except Exception:
                self.close()
                raise
    class PinnedHandler(urllib.request.HTTPSHandler):
        def https_open(self,req):
            return self.do_open(PinnedConnection,req)
    class NoRedirect(urllib.request.HTTPRedirectHandler):
        def redirect_request(self,*args,**kwargs):
            return None
    handlers=[urllib.request.ProxyHandler({}),PinnedHandler(),NoRedirect()]
    if user is not None:
        manager=urllib.request.HTTPPasswordMgrWithDefaultRealm()
        manager.add_password(None,f"https://{ip}/",user,password)
        handlers.append(urllib.request.HTTPDigestAuthHandler(manager))
    return urllib.request.build_opener(*handlers)

# Optional authenticated read-only diagnostic of the VTO's own cloud sessions.
# HA1 is a password-equivalent for this device/realm, not a password-encryption
# mechanism. No plaintext password, session token, serial or raw table is saved.
CLOUD_CONF=STATE/"cloud-monitor.json"
CLOUD_INTERVAL=60
CLOUD_RETRY=180
CLOUD_STALE=165
# Proactive renewal before the observed ~31-minute session limit.
CLOUD_SESSION_MAX_AGE=25*60
CLOUD_RELOGIN_MIN_INTERVAL=5*60

class CloudAuthError(RuntimeError):pass
class CloudTransportError(RuntimeError):pass
class CloudSessionError(CloudTransportError):pass

def rpc_session(value):
    return ((isinstance(value,str) and 1<=len(value)<=256 and not any(c.isspace() or ord(c)<32 for c in value))
            or (type(value) is int and value>0))

class VtoRpcClient:
    """Only the five RPC methods needed for authenticated read-only monitoring."""
    def __init__(self,ip,pin,user):
        address=ipaddress.IPv4Address(ip)
        if not address.is_private or address.is_loopback or address.is_multicast or address.is_unspecified or address.is_link_local:
            raise ValueError("Adresse privée du VTO non valide.")
        if not isinstance(user,str) or not re.fullmatch(r"[a-zA-Z0-9_.-]{1,64}",user):
            raise ValueError("Identifiant Dahua incorrect.")
        self.ip=str(address)
        self.user=user
        self.opener=vto_https_opener(self.ip,pin)
        self.session=None
        self.counter=0

    def request(self,method,params,session=None):
        if method=="global.login":path="RPC2_Login"
        elif method in ("global.logout","global.keepAlive","Nat.getTurnStatus","configManager.getConfig"):
            path="RPC2"
            if method=="configManager.getConfig" and params!={"name":"VSP_PaaS","onlyLocal":False}:
                raise RuntimeError("Lecture RPC non autorisée.")
        else:raise RuntimeError("Méthode RPC non autorisée.")
        self.counter+=1
        data={"method":method,"params":params,"id":self.counter}
        if session is not None:data["session"]=session
        req=urllib.request.Request(f"https://{self.ip}/{path}",data=json.dumps(data).encode(),headers={"Content-Type":"application/json"})
        try:
            with self.opener.open(req,timeout=8) as response:
                raw=response.read(524289)
            if len(raw)>524288:raise CloudTransportError("Réponse cloud VTO trop longue.")
            result=json.loads(raw)
            if not isinstance(result,dict) or result.get("id")!=self.counter:
                raise CloudTransportError("Réponse RPC VTO non reconnue.")
            return result
        except urllib.error.HTTPError as error:
            if path=="RPC2_Login" and error.code in (401,403):
                raise CloudAuthError("Authentification cloud refusée par le VTO.") from None
            raise CloudTransportError(f"Lecture cloud VTO : HTTP {error.code}.") from None
        except urllib.error.URLError as error:
            if isinstance(error.reason,ssl.SSLError):
                raise CloudAuthError("HTTPS du VTO non vérifié : vérifiez son certificat.") from None
            raise CloudTransportError("Connexion cloud VTO locale non confirmée.") from None
        except (OSError,ValueError,TypeError,UnicodeError,http.client.HTTPException):
            raise CloudTransportError("Échange RPC VTO interrompu ou non reconnu.") from None

    def login(self,password=None,verifier=None):
        first=self.request("global.login",{"userName":self.user,"password":"","clientType":"Web3.0"})
        p=first.get("params")
        challenge=first.get("session")
        if first.get("result") is not False or not isinstance(p,dict) or p.get("encryption")!="Default" or not rpc_session(challenge):
            raise CloudAuthError("Authentification RPC non reconnue ou refusée. Aucun autre essai.")
        realm=p.get("realm")
        random_value=p.get("random")
        if not isinstance(realm,str) or not 1<=len(realm)<=256 or type(random_value) not in (str,int) or not 1<=len(str(random_value))<=128:
            raise CloudAuthError("Challenge Dahua non reconnu.")
        realm_hash=hashlib.sha256(realm.encode()).hexdigest()
        if verifier is None:
            if not isinstance(password,str) or not password:raise CloudAuthError("Mot de passe Dahua requis.")
            ha1=hashlib.md5(f"{self.user}:{realm}:{password}".encode()).hexdigest().upper()
        else:
            if not hmac.compare_digest(realm_hash,verifier["realm_hash"]):
                raise CloudAuthError("Domaine d'authentification VTO modifié. Réactive le diagnostic.")
            ha1=verifier["ha1"]
        digest=hashlib.md5(f"{self.user}:{random_value}:{ha1}".encode()).hexdigest().upper()
        second=self.request("global.login",{"userName":self.user,"password":digest,"clientType":"Web3.0",
                        "loginType":"Direct","authorityType":"Default","passwordType":"Default"},challenge)
        if second.get("result") is not True:
            vto_session_invalidate()
            VTO_CONTEXT.candidate=None
            raise CloudAuthError("Authentification cloud refusée. Diagnostic à reconfigurer.")
        session=second.get("session",challenge)
        if not rpc_session(session):raise CloudAuthError("Session RPC non reconnue.")
        self.session=session
        return {"realm_hash":realm_hash,"ha1":ha1}

    def keepalive(self):
        if self.session is None:raise CloudTransportError("Session RPC absente.")
        r=self.request("global.keepAlive",{"timeout":300,"active":False},self.session)
        if r.get("result") is not True:raise CloudSessionError("Session cloud VTO expirée ou indisponible.")

    def statuses(self):
        if self.session is None:raise CloudTransportError("Session RPC absente.")
        nat=self.request("Nat.getTurnStatus",None,self.session)
        params=nat.get("params")
        status=params.get("Status") if isinstance(params,dict) else None
        value=status.get("Status") if isinstance(status,dict) else None
        p2p={"online":"online","offline":"offline","connecting":"connecting"}.get(value.lower(),"unknown") if nat.get("result") is True and isinstance(value,str) else "unknown"
        paas_result=self.request("configManager.getConfig",{"name":"VSP_PaaS","onlyLocal":False},self.session)
        params=paas_result.get("params")
        table=params.get("table") if isinstance(params,dict) else None
        paas="unknown"
        if paas_result.get("result") is True and isinstance(table,dict):
            if table.get("Enable") is False:paas="disabled"
            elif table.get("Enable") is True and type(table.get("Online")) is bool:
                paas="online" if table["Online"] else "offline"
        return {"p2p":p2p,"paas":paas}

    def close(self,logout=True):
        session=self.session
        self.session=None
        if session is not None and logout:
            try:self.request("global.logout",None,session)
            except Exception:pass

def cloud_status_message(status):
    if status["p2p"]=="online" and status["paas"]=="online":
        return "P2P et PaaS déclarés en ligne par le VTO. Test d'appel DMSS indépendant."
    if "unknown" in status.values():
        return "Un état cloud n'a pas été confirmé par le VTO."
    return "Au moins un service cloud VTO n'est pas en ligne. Vérifiez la connexion du portier."

class CloudMonitor:
    def __init__(self):
        self.lock=threading.Lock()
        self.wake=threading.Event()
        self.saved=None
        self.valid=True
        self.generation=0
        self.phase="disabled"
        self.message="Surveillance cloud à activer."
        self.sampled=None
        self.checked=None
        self.client=None  # used only by the background worker
        self.session_started=None
        self.last_relogin=None
        self.worker_generation=None
        self.retry_after=0

    def load(self):
        try:
            info=CLOUD_CONF.lstat()
            if not stat.S_ISREG(info.st_mode) or info.st_uid!=os.geteuid() or info.st_mode&0o077 or info.st_size>8192:raise ValueError
            d=json.loads(CLOUD_CONF.read_text())
            if not isinstance(d,dict) or set(d)!={"ip","fingerprint","username","realm_hash","ha1","blocked"}:raise ValueError
            ip=ipaddress.IPv4Address(d["ip"])
            if not ip.is_private or ip.is_loopback or ip.is_multicast or ip.is_unspecified or ip.is_link_local:raise ValueError
            if (not isinstance(d["username"],str) or not re.fullmatch(r"[a-zA-Z0-9_.-]{1,64}",d["username"])
                or not isinstance(d["realm_hash"],str) or not re.fullmatch(r"[0-9a-f]{64}",d["realm_hash"])
                or not isinstance(d["ha1"],str) or not re.fullmatch(r"[A-F0-9]{32}",d["ha1"]) or type(d["blocked"]) is not bool):raise ValueError
            d["fingerprint"]=fingerprint(d["fingerprint"])
            self.saved=d
            self.phase="blocked" if d["blocked"] else "starting"
            self.message="Authentification suspendue : réactivez le diagnostic." if d["blocked"] else "Premier contrôle cloud en attente."
        except FileNotFoundError:pass
        except (OSError,ValueError,TypeError,KeyError,UnicodeError):
            self.valid=False
            self.phase="blocked"
            self.message="Identifiant cloud illisible ou permissions incorrectes. Supprimez puis reconfigurez la surveillance."

    def matches(self,saved,ip,pin):
        return bool(saved and saved["ip"]==ip and pin and hmac.compare_digest(saved["fingerprint"],pin))

    def snapshot(self,ip,trust):
        with self.lock:
            saved=self.saved
            phase=self.phase
            message=self.message
            status=self.sampled
            bound=self.matches(saved,ip,trust.get("fingerprint",""))
            if saved and not bound:
                phase="target_changed"
                message="Adresse ou certificat VTO modifié. Réactive la surveillance cloud."
            if not bound or not self.valid or phase!="ready" or self.checked is None or time.monotonic()-self.checked>CLOUD_STALE:
                status=None
                if phase=="ready":
                    phase="starting"
                    message="Contrôle cloud récent non disponible."
            return {"configured":saved is not None or not self.valid,"valid":self.valid,"enabled":bool(bound and self.valid and not saved["blocked"]),
                    "can_enable":bool(trust.get("fingerprint")),"username":saved["username"] if saved else trust.get("username","admin"),
                    "phase":phase,"message":message,"p2p":status["p2p"] if status else "unknown",
                    "paas":status["paas"] if status else "unknown","last_check":status["time"] if status else None}

    def activate(self,data,ip,trust):
        if not isinstance(data,dict) or data.get("ip")!=ip or data.get("confirm") is not True:
            raise ValueError("Confirmation et adresse VTO requises.")
        with self.lock:
            if not self.valid:raise RuntimeError("Supprimez d'abord l'ancien identifiant cloud illisible.")
        pin,user,password=vto_credentials({**data,"fingerprint":trust.get("fingerprint","")},ip)
        client=VtoRpcClient(ip,pin,user)
        try:
            verifier=client.login(password=password)
            status=client.statuses()
            if "unknown" in status.values():raise RuntimeError("Le compte ou le firmware ne fournit pas les deux états cloud. Aucun identifiant conservé.")
        finally:client.close()
        saved={"ip":ip,"fingerprint":pin,"username":user,**verifier,"blocked":False}
        with self.lock:
            if not self.valid:raise RuntimeError("Supprimez d'abord l'ancien identifiant cloud illisible.")
            try:atomic(CLOUD_CONF,json.dumps(saved,separators=(",",":")))
            except OSError:raise RuntimeError("Impossible d'enregistrer l'identifiant cloud local.") from None
            self.saved=saved
            self.generation+=1
            self.phase="ready"
            self.message=cloud_status_message(status)
            self.sampled={**status,"time":int(time.time())}
            self.checked=time.monotonic()
            self.wake.set()
        return self.snapshot(ip,trust)

    def deactivate(self,ip,trust):
        with self.lock:
            try:CLOUD_CONF.unlink(missing_ok=True)
            except OSError:raise RuntimeError("Suppression de l'identifiant cloud non confirmée.") from None
            self.saved=None
            self.valid=True
            self.generation+=1
            self.phase="disabled"
            self.message="Surveillance cloud désactivée ; identifiant local supprimé."
            self.sampled=None
            self.checked=None
            self.wake.set()
            try:
                if CLOUD_CONF.parent.is_dir():
                    fd=os.open(CLOUD_CONF.parent,os.O_DIRECTORY)
                    try:os.fsync(fd)
                    finally:os.close(fd)
            except OSError:
                raise RuntimeError("Surveillance arrêtée ; persistance de la suppression non confirmée.") from None
        return self.snapshot(ip,trust)

    def still_enabled(self,generation):
        with self.lock:return self.valid and self.saved is not None and not self.saved["blocked"] and self.generation==generation

    def close_client(self,logout=True):
        if self.client:
            self.client.close(logout)
            self.client=None
        self.session_started=None

    def open_client(self,ip,saved):
        self.client=VtoRpcClient(ip,saved["fingerprint"],saved["username"])
        self.client.login(verifier=saved)
        self.session_started=time.monotonic()
    
    def sample(self):
        with self.lock:
            generation=self.generation
            saved=dict(self.saved) if self.saved else None
            valid=self.valid
        if self.worker_generation!=generation:
            self.close_client()
            self.worker_generation=generation
            self.retry_after=0
            self.last_relogin=None
        if not valid or not saved or saved["blocked"]:
            self.close_client()
            return
        if not LOCK.acquire(blocking=False):return
        try:
            ip=setup_settings(config(CFG.read_text()))["ip"]
            trust=vto_trust(ip)
        except (OSError,ValueError,configparser.Error,UnicodeError):return
        finally:LOCK.release()
        if not self.matches(saved,ip,trust.get("fingerprint","")):
            self.close_client()
            return
        if time.monotonic()<self.retry_after or not self.still_enabled(generation):return
        try:
            # Refresh an old session before a possible maximum lifetime.
            # Never carry forward a previous cloud state as a successful read.
            now=time.monotonic()
            if self.client is not None and (self.session_started is None or now-self.session_started>=CLOUD_SESSION_MAX_AGE):
                self.close_client()
                if not self.still_enabled(generation):return
            if self.client is None:
                self.open_client(ip,saved)
            else:
                try:self.client.keepalive()
                except CloudSessionError:
                    # One prompt reconnect on an explicitly rejected session.
                    # Rate-limit repeated attempts; auth failures retain the normal blocking behavior.
                    if self.last_relogin is not None and now-self.last_relogin<CLOUD_RELOGIN_MIN_INTERVAL:raise
                    self.last_relogin=now
                    self.close_client(logout=False)
                    if not self.still_enabled(generation):return
                    self.open_client(ip,saved)
            if not self.still_enabled(generation):
                self.close_client()
                return
            status=self.client.statuses()
            with self.lock:
                if self.generation==generation and self.saved is not None and not self.saved["blocked"]:
                    self.phase="ready"
                    self.message=cloud_status_message(status)
                    self.sampled={**status,"time":int(time.time())}
                    self.checked=time.monotonic()
        except CloudAuthError as e:
            self.close_client(logout=False)
            with self.lock:
                if self.generation==generation and self.saved is not None:
                    blocked={**self.saved,"blocked":True}
                    try:atomic(CLOUD_CONF,json.dumps(blocked,separators=(",",":")))
                    except OSError:self.valid=False
                    self.saved=blocked
                    self.phase="blocked"
                    self.message=str(e)
                    self.sampled=self.checked=None
        except (CloudTransportError,OSError,ValueError,RuntimeError,TypeError):
            self.close_client(logout=False)
            self.retry_after=time.monotonic()+CLOUD_RETRY
            with self.lock:
                if self.generation==generation and self.saved is not None:
                    self.phase="unconfirmed"
                    self.message="État cloud VTO non confirmé. Nouveau contrôle différé ; SIP inchangé."
                    self.sampled=self.checked=None

CLOUD=CloudMonitor()

def cloud_worker():
    while True:
        CLOUD.wake.clear()
        started=time.monotonic()
        try:CLOUD.sample()
        except Exception:
            # Unknown protocol/storage errors never cause any SIP action.
            CLOUD.close_client(logout=False)
            CLOUD.retry_after=time.monotonic()+CLOUD_RETRY
        CLOUD.wake.wait(max(1,CLOUD_INTERVAL-(time.monotonic()-started)))

class VtoClient:
    """CGI Dahua autorisées, HTTPS avec épinglage exact du certificat vérifié."""
    def __init__(self,ip,pin,user,password):
        self.ip=ip
        self.opener=vto_https_opener(ip,pin,user,password)

    def call(self,kind,params):
        # Aucune URL ni réponse brute dans les journaux ou les erreurs.
        endpoints={"find":"recordFinder.cgi","insert":"recordUpdater.cgi","config":"configManager.cgi"}
        url=f"https://{self.ip}/cgi-bin/{endpoints[kind]}?"+urlencode(params,quote_via=quote)
        try:
            with self.opener.open(url,timeout=10) as response:
                body=response.read(524289)
            if len(body)>524288: raise RuntimeError("Réponse VTO trop longue.")
            return body.decode("utf-8-sig")
        except urllib.error.HTTPError as error:
            if error.code in (401,403):
                vto_session_invalidate()
                VTO_CONTEXT.candidate=None
                raise RuntimeError("Authentification Dahua refusée.") from None
            raise RuntimeError(f"VTO : réponse HTTP {error.code}.") from None
        except urllib.error.URLError as error:
            if isinstance(error.reason,ssl.SSLError):
                vto_session_invalidate()
                VTO_CONTEXT.candidate=None
                raise RuntimeError("Connexion HTTPS VTO refusée : vérifiez le certificat et son empreinte.") from None
            raise RuntimeError("VTO inaccessible sur HTTPS (port 443).") from None
        except (OSError,UnicodeError,http.client.HTTPException):
            raise RuntimeError("Échange HTTPS VTO interrompu ou réponse non reconnue.") from None

    def call_times(self):
        return parse_vto_call_times(self.call("config",{"action":"getConfig","name":"VideoTalkPhoneGeneral"}))

    def set_ring_seconds(self,seconds):
        if type(seconds) is not int or seconds not in (30,60):
            raise ValueError("Durée prise en charge : 30 ou 60 secondes.")
        response=self.call("config",{"action":"setConfig",VTO_RING_KEY:seconds})
        if response.strip()!="OK":
            raise RuntimeError("Écriture VTO non confirmée.")

    def records(self):
        return parse_vto_records(self.call("find",{"action":"find","name":"VideoTalkContact","count":100}))

    def insert(self,room,first,last,nick,password):
        response=self.call("insert",{"action":"insert","name":"VideoTalkContact",
            "Type":"VTH","FirstName":first,"FamilyName":last,"NickName":nick,
            "VTShortNumber":room,"VTMiddleNumber":room,"VTLongNumber":room,
            "GroupNumber":"-1","RegisterType":"public","VTHPassword":password})
        recno=re.fullmatch(r"recno\s*=\s*([0-9]+)",response.strip(),re.I)
        if not recno: raise RuntimeError("Réponse de création VTO non reconnue.")
        return int(recno.group(1))

    def update(self,record,fields):
        response=self.call("insert",{"action":"update","name":"VideoTalkContact",
            "recno":record["RecNo"],"VTShortNumber":record["VTShortNumber"],**fields})
        if response.strip()!="OK": raise RuntimeError("Réponse de modification VTO non reconnue.")

    def remove(self,record):
        response=self.call("insert",{"action":"remove","name":"VideoTalkContact","recno":record["RecNo"]})
        if response.strip()!="OK": raise RuntimeError("Réponse de suppression VTO non reconnue.")

# Only index 1 was timed end-to-end on the VTO6631Q-WP prototype.
# Never write the whole config table or guess an index on another firmware.
VTO_RING_KEY="VideoTalkPhoneGeneral.TimeLimit[1].MaxRingingTime"
VTO_TIME_KEYS={
    f"VideoTalkPhoneGeneral.TimeLimit[{i}].{field}"
    for i in range(3)
    for field in ("MaxConnectingTime","MaxLeaveWordTime","MaxRingingTime")
}

def parse_vto_call_times(raw):
    times={}
    for line in raw.splitlines():
        key,sep,value=line.partition("=")
        if not key.startswith("table.VideoTalkPhoneGeneral.TimeLimit["):
            continue
        key=key[len("table."):]
        if not sep or key in times:
            raise RuntimeError("Paramètres d'appel VTO ambigus : aucune modification.")
        if not re.fullmatch(r"[0-9]{1,6}",value.strip()):
            raise RuntimeError("Format des durées VTO non reconnu : aucune modification.")
        times[key]=int(value.strip())
    if not VTO_TIME_KEYS.issubset(times):
        raise RuntimeError("Paramètres d'appel non reconnus sur ce VTO : aucune modification.")
    return times

def vto_call_timing(data,write=False):
    with LOCK:
        settings=extract(config(CFG.read_text()))
        pin,user,password=vto_credentials(data,settings["ip"])
        if write:
            seconds=data.get("seconds")
            expected=data.get("expected_seconds")
            if type(seconds) is not int or seconds not in (30,60):
                raise ValueError("Choisissez 30 ou 60 secondes.")
            if type(expected) is not int or not 0<=expected<=999999:
                raise ValueError("Lis d'abord la durée actuelle du VTO.")
        client=VtoClient(settings["ip"],pin,user,password)
        before=client.call_times()
        actual=before[VTO_RING_KEY]
        if write:
            if actual!=expected:
                raise ValueError("La durée du VTO a changé depuis la lecture. Actualisez avant de modifier.")
            if actual!=seconds:
                try:
                    client.set_ring_seconds(seconds)
                    after=client.call_times()
                except (RuntimeError,OSError) as exc:
                    raise RuntimeError("Écriture ou relecture VTO non confirmée. Relis la durée avant de réessayer ; Linphone inchangé.") from None
                expected_times={**before,VTO_RING_KEY:seconds}
                if after!=expected_times:
                    if after[VTO_RING_KEY]!=seconds:
                        raise RuntimeError("Le VTO n'a pas confirmé la durée demandée. Relis la valeur ; Linphone inchangé.")
                    raise RuntimeError("D'autres durées VTO diffèrent après l'écriture. Contrôle les réglages Dahua ; Linphone inchangé.")
                actual=after[VTO_RING_KEY]
        atomic(VTO_TRUST,json.dumps({"ip":settings["ip"],"fingerprint":pin,"username":user}))
        return {"ring_seconds":actual,"vto":{"fingerprint":pin,"username":user},
                "message":f"Durée {'appliquée et vérifiée' if write else 'lue sur le VTO'} : {actual} secondes."
                    +(" Testez un appel réel. Linphone inchangé." if write else "")}

VTO_NUMBERS=("VTShortNumber","VTMiddleNumber","VTLongNumber")
VTO_FIELDS=set(VTO_NUMBERS)|{"Type","RecNo","RegisterType","NickName","FirstName","FamilyName","LastName","GroupNumber"}

def parse_vto_records(raw):
    found=None; records={}
    for line in raw.splitlines():
        if line.startswith("found="):
            if found is not None or not re.fullmatch(r"[0-9]+",line[6:].strip()):
                raise RuntimeError("Liste VTO non reconnue.")
            found=int(line[6:].strip())
        match=re.fullmatch(r"records\[([0-9]+)\]\.([A-Za-z0-9_]+)=(.*)",line)
        if match and match.group(2) in VTO_FIELDS:
            index=int(match.group(1)); field=match.group(2)
            if index>=100: raise RuntimeError("Liste VTO trop longue.")
            record=records.setdefault(index,{})
            if field in record: raise RuntimeError("Liste VTO ambiguë.")
            record[field]=match.group(3).strip() if field!="NickName" else match.group(3)
    if found is None or not 0<=found<100 or set(records)!=set(range(found)):
        raise RuntimeError("Liste VTO incomplète ou trop longue (limite prototype : 99 appareils).")
    for record in records.values():
        if not record.get("Type") or not any(record.get(k) for k in VTO_NUMBERS):
            raise RuntimeError("Un appareil VTO possède des numéros incomplets : vérifiez la liste avant création.")
    return list(records.values())

def matching_rooms(records,room):
    return [r for r in records if any(r.get(k)==room for k in VTO_NUMBERS)]

def managed_record(records,room):
    rows=matching_rooms(records,room)
    if len(rows)!=1: raise ValueError(f"Chambre {room} absente ou ambiguë sur le VTO.")
    record=rows[0]
    if (record.get("Type")!="VTH" or record.get("RegisterType","").lower()!="public"
         or not re.fullmatch(r"[1-9][0-9]*",record.get("RecNo",""))
         or any(record.get(k)!=room for k in VTO_NUMBERS)
         or sum(r.get("RecNo")==record["RecNo"] for r in records)!=1):
        raise ValueError(f"Chambre {room} non standard : opération refusée.")
    return record

def managed_rooms(records,settings):
    result=[]
    local={r["room"] for r in settings["rooms"]}
    for room in setup_rooms(records):
        try: record=managed_record(records,room)
        except ValueError: continue
        result.append({"room":room,"local_sip":room in local,"recno":record["RecNo"],"first_name":record.get("FirstName",""),
            "last_name":record.get("FamilyName",record.get("LastName","")),"nickname":record.get("NickName","")})
    return result

def room_names(data):
    names=[]
    for field in ("first_name","last_name","nickname"):
        name=data.get(field,"")
        if not isinstance(name,str) or len(name.encode("utf-8"))>64 or any(ord(c)<32 or ord(c)==127 for c in name):
            raise ValueError("Prénom, nom et pseudo : 64 octets UTF-8 maximum, sans caractère de contrôle.")
        names.append(name.strip())
    return names

def vto_connect(data,settings):
    pin,user,password=vto_credentials(data,settings["ip"])
    client=VtoClient(settings["ip"],pin,user,password)
    records=client.records()
    # Mémoriser seulement l'empreinte publique et l'identifiant, jamais le mot de passe.
    atomic(VTO_TRUST,json.dumps({"ip":settings["ip"],"fingerprint":pin,"username":user}))
    return client,records

def check_vto(data):
    with LOCK:
        settings=extract(config(CFG.read_text()))
        _,records=vto_connect(data,settings)
        result=current()
        result["managed_rooms"]=managed_rooms(records,settings)
        result["vto_message"]=f"Connexion VTO vérifiée : {len(records)} appareils trouvés. Empreinte mémorisée."
        return result

def create_vto_room(data):
    with LOCK:
        raw=CFG.read_text(); settings=extract(config(raw))
        existing=[r["room"] for r in settings["rooms"]]
        if data.get("existing_rooms")!=existing:
            raise ValueError("La liste SIP a changé. Actualisez la page avant de créer le logement.")
        room=data.get("room")
        password=data.get("sip_password")
        if not isinstance(room,str) or not ROOM.fullmatch(room):
            raise ValueError("Numéro de chambre invalide (1 à 12 chiffres).")
        if room in existing: raise ValueError(f"La chambre {room} existe déjà dans Linphone.")
        if not isinstance(password,str) or not 4<=len(password)<=32 or any(ord(c)<32 or ord(c)>126 for c in password):
            raise ValueError("Mot de passe SIP : 4 à 32 caractères ASCII imprimables.")
        first,last,nick=room_names(data)
        desired={"ip":settings["ip"],"port":settings["port"],
                 "rooms":[{"room":r} for r in existing]+[{"room":room,"password":password}]}
        build(raw,desired) # Valider la future configuration avant toute écriture sur le VTO.
        if not sysinfo()["active"]: raise RuntimeError("Démarrez d'abord le service SIP.")
        client,records=vto_connect(data,settings)
        if matching_rooms(records,room):
            raise ValueError(f"La chambre {room} existe déjà sur le VTO. Pour l'associer, utilisez « Ajouter SIP seul ».")
        try:
            number=client.insert(room,first,last,nick,password)
        except Exception:
            # Ne jamais réémettre automatiquement une requête d'insertion incertaine.
            raise RuntimeError(f"Création VTO non confirmée pour {room}. Actualisez la liste Dahua avant de recommencer. Linphone inchangé.") from None
        try:
            matches=matching_rooms(client.records(),room)
            if len(matches)!=1: raise RuntimeError
            record=matches[0]
            if (record.get("RecNo")!=str(number) or record.get("Type")!="VTH"
                or record.get("RegisterType","").lower()!="public"
                or record.get("NickName","")!=nick
                or ("GroupNumber" in record and record["GroupNumber"]!="-1")
                or any(record.get(k)!=room for k in VTO_NUMBERS)):
                raise RuntimeError
            for key,expected in (("FirstName",first),("FamilyName",last)):
                if key in record and record[key]!=expected: raise RuntimeError
        except Exception:
            raise RuntimeError(f"Le VTO a répondu à la création de {room}, mais sa fiche n'est pas vérifiée. Contrôle-la côté Dahua ; Linphone inchangé.") from None
        try:
            latest=extract(config(CFG.read_text()))
            if (latest["ip"],latest["port"],[r["room"] for r in latest["rooms"]])!=(settings["ip"],settings["port"],existing):
                raise RuntimeError("Configuration SIP modifiée pendant la création.")
            result=apply(desired)
        except Exception:
            raise RuntimeError(f"Chambre {room} créée sur le VTO, mais application SIP non confirmée. Vérifiez le service ; si la chambre manque dans Linphone, utilisez « Ajouter SIP seul ». Aucune suppression VTO automatique.") from None
        # L'état 'actif' du processus ne suffit pas : attendre les enregistrements.
        deadline=time.monotonic()+15
        while not all(r.get("registered") is True for r in result["rooms"]) and time.monotonic()<deadline:
            time.sleep(2)
            result=current()
        pending=[r["room"] for r in result["rooms"] if r.get("registered") is not True]
        if pending:
            result["vto_message"]=f"Chambre {room} créée sur le VTO et configurée dans Linphone. Enregistrement SIP non confirmé pour : {', '.join(pending)}. Actualisez puis testez les appels."
            result["vto_warning"]=True
        else:
            result["vto_message"]=f"Chambre {room} créée sur le VTO et enregistrée dans Linphone. Les {len(result['rooms'])} comptes SIP sont enregistrés. Testez un appel."
        result["managed_rooms"]=managed_rooms([*records,record],result)
        return result

def change_vto_room(data,remove=False):
    if not remove:
        raise ValueError("Modification VTO suspendue : ce firmware peut créer une ligne fantôme. Modifiez la fiche dans Dahua et, si nécessaire, le mot de passe dans la liste SIP seule.")
    with LOCK:
        raw=CFG.read_text(); settings=extract(config(raw))
        existing=[r["room"] for r in settings["rooms"]]
        room=data.get("room")
        if not isinstance(room,str) or not ROOM.fullmatch(room) or data.get("existing_rooms")!=existing:
            raise ValueError("Liste SIP modifiée ou chambre absente. Actualisez puis vérifiez la connexion VTO.")
        local_sip=room in existing
        if data.get("local_sip") is not local_sip:
            raise ValueError("Origine du logement modifiée. Relisez la liste.")
        if remove and (data.get("confirm")!=f"SUPPRIMER {room}" or (local_sip and len(existing)<2)):
            raise ValueError("Confirmation exacte requise ; le dernier compte SIP ne peut pas être supprimé.")
        password=data.get("sip_password","")
        if not isinstance(password,str) or (password and (not 4<=len(password)<=32 or any(ord(c)<32 or ord(c)>126 for c in password))):
            raise ValueError("Nouveau mot de passe SIP : 4 à 32 caractères ASCII imprimables, ou vide pour le conserver.")
        first,last,nick=room_names(data)
        desired={"ip":settings["ip"],"port":settings["port"],"rooms":[
            {"room":r,**({"password":password} if r==room and password and not remove else {})}
            for r in existing if not (remove and r==room)]}
        if local_sip and (remove or password):
            build(raw,desired)
            if not sysinfo()["active"]: raise RuntimeError("Démarrez d'abord le service SIP.")
        client,records=vto_connect(data,settings)
        record=managed_record(records,room)
        if data.get("recno")!=record["RecNo"]:
            raise ValueError("La fiche VTO a changé. Vérifiez de nouveau la connexion.")
        expected={"first_name":record.get("FirstName",""),"last_name":record.get("FamilyName",record.get("LastName","")),
                  "nickname":record.get("NickName","")}
        if data.get("original")!=expected:
            raise ValueError("La fiche VTO a été modifiée. Relisez-la avant de continuer.")
        # Seulement les champs explicitement modifiés ; aucune renumérotation ni mutation du type.
        fields={}
        for key,new,old in (("FirstName",first,expected["first_name"]),("FamilyName",last,expected["last_name"]),("NickName",nick,expected["nickname"])):
            if new!=old: fields[key]=new
        if password: fields["VTHPassword"]=password
        if not remove and not fields: raise ValueError("Aucune modification demandée.")
        try:
            if remove: client.remove(record)
            else: client.update(record,fields)
            after=client.records()
            # S'assurer que les autres fiches n'ont pas changé (hors états réseau).
            other_before={r.get("RecNo"):r for r in records if r is not record}
            other_after={r.get("RecNo"):r for r in after if r.get("RecNo")!=record["RecNo"]}
            if other_before!=other_after: raise RuntimeError
            if remove:
                if matching_rooms(after,room) or any(r.get("RecNo")==record["RecNo"] for r in after): raise RuntimeError
            else:
                actual=managed_record(after,room)
                if actual["RecNo"]!=record["RecNo"]: raise RuntimeError
                for key in ("FirstName","FamilyName","NickName"):
                    if key in fields and actual.get(key,"")!=fields[key]: raise RuntimeError
        except Exception:
            raise RuntimeError(f"Opération VTO non confirmée pour {room}. Contrôlez la fiche Dahua avant de réessayer ; Linphone inchangé.") from None
        if local_sip and (remove or password):
            try:
                latest=extract(config(CFG.read_text()))
                if (latest["ip"],latest["port"],[r["room"] for r in latest["rooms"]])!=(settings["ip"],settings["port"],existing):
                    raise RuntimeError
                result=apply(desired)
            except Exception:
                raise RuntimeError(f"Le VTO a été {'modifié' if not remove else 'mis à jour (chambre supprimée)'}, mais la modification SIP n'est pas confirmée. Vérifiez le service et corrigez la chambre {room} dans la liste SIP seule.") from None
            deadline=time.monotonic()+15
            while not all(r.get("registered") is True for r in result["rooms"]) and time.monotonic()<deadline:
                time.sleep(2);result=current()
        else: result=current()
        result["managed_rooms"]=managed_rooms(after,result)
        result["vto_message"]=f"Chambre {room} "+(("supprimée sur le VTO et dans Linphone." if local_sip else "supprimée sur le VTO uniquement ; service SIP inchangé.") if remove else "modifiée sur le VTO"+(" et dans Linphone." if password else " ; compte SIP inchangé."))
        pending=[r["room"] for r in result["rooms"] if r.get("registered") is not True]
        if pending:
            result["vto_message"]+=" Enregistrements SIP à vérifier : "+", ".join(pending)+"."
            result["vto_warning"]=True
        return result

# Journal of observed connectivity transitions, independent from SIP repair.
# Only enumerated states and timestamps are written, never credentials/raw replies.
DIAG_HISTORY_FILE=STATE/"diagnostic-history.json"
DIAG_HISTORY_MAX=300
DIAG_HISTORY_INTERVAL=15
DIAG_HISTORY_GRACE=180
DIAG_CHANNELS={"internet":"Internet InterLink","p2p":"P2P du VTO","paas":"PaaS du VTO"}
DIAG_LABELS={
    "internet":{"ok":"Accessible","limited":"Accès limité","unconfirmed":"Accès non confirmé",
                "unknown":"Contrôle indisponible","monitor_off":"Test désactivé","storage_error":"Réglage illisible"},
    "p2p":{"online":"En ligne","offline":"Hors ligne","connecting":"Connexion en cours",
           "unknown":"État non vérifié","monitor_off":"Surveillance désactivée","blocked":"Authentification suspendue",
           "target_changed":"VTO à reconfigurer","unconfirmed":"Lecture non confirmée"},
    "paas":{"online":"En ligne","offline":"Hors ligne","disabled":"Service désactivé sur le VTO",
            "unknown":"État non vérifié","monitor_off":"Surveillance désactivée","blocked":"Authentification suspendue",
            "target_changed":"VTO à reconfigurer","unconfirmed":"Lecture non confirmée"}
}
DIAG_GOOD={"internet":"ok","p2p":"online","paas":"online"}
DIAG_FAULT={"internet":{"limited","unconfirmed"},"p2p":{"offline","connecting"},"paas":{"offline"}}

def diagnostic_states(connectivity,cloud,include_pending=True):
    """Distinguish no proof of Internet from an explicitly offline VTO."""
    internet=connectivity["internet"]
    if not connectivity["valid"]:status="storage_error"
    elif not connectivity["enabled"]:status="monitor_off"
    elif internet["status"] in ("ok","limited","unconfirmed"):status=internet["status"]
    else:status="unknown" if include_pending else None
    result={"internet":status}
    for channel in ("p2p","paas"):
        if not cloud["configured"]:status="monitor_off"
        elif cloud["phase"] in ("blocked","target_changed","unconfirmed"):status=cloud["phase"]
        elif cloud["phase"]=="ready":
            status=cloud[channel] if cloud[channel] in DIAG_LABELS[channel] else "unknown"
        else:status="unknown" if include_pending else None
        result[channel]=status
    return result

def diagnostic_epoch(value):
    return type(value) is int and 0<=value<4102444800

class DiagnosticHistory:
    def __init__(self):
        self.lock=threading.Lock()
        self.valid=True
        self.states={}
        self.events=[]
        self.started=time.monotonic()

    def load(self):
        try:
            info=DIAG_HISTORY_FILE.lstat()
            if not stat.S_ISREG(info.st_mode) or info.st_uid!=os.geteuid() or info.st_mode&0o077 or info.st_size>131072:raise ValueError
            d=json.loads(DIAG_HISTORY_FILE.read_text())
            if not isinstance(d,dict) or set(d)!={"version","states","events"} or type(d["version"]) is not int or d["version"]!=1:raise ValueError
            states=d["states"];events=d["events"]
            if not isinstance(states,dict) or any(channel not in DIAG_CHANNELS for channel in states):raise ValueError
            if not isinstance(events,list) or len(events)>DIAG_HISTORY_MAX:raise ValueError
            for channel,state in states.items():
                if not isinstance(state,dict) or set(state)!={"status","since"} or state["status"] not in DIAG_LABELS[channel] or not diagnostic_epoch(state["since"]):raise ValueError
            for e in events:
                if not isinstance(e,dict) or set(e)!={"channel","previous","status","time","elapsed"}:raise ValueError
                ch=e["channel"]
                if ch not in DIAG_CHANNELS or e["status"] not in DIAG_LABELS[ch] or (e["previous"] is not None and e["previous"] not in DIAG_LABELS[ch]) or not diagnostic_epoch(e["time"]):raise ValueError
                if e["elapsed"] is not None and not diagnostic_epoch(e["elapsed"]):raise ValueError
            self.states=states
            self.events=events
        except FileNotFoundError:pass
        except (OSError,ValueError,TypeError,KeyError,UnicodeError):
            self.valid=False

    def observe(self,connectivity,cloud,now=None):
        now=int(time.time()) if now is None else now
        if not diagnostic_epoch(now):return
        observed=diagnostic_states(connectivity,cloud,time.monotonic()-self.started>=DIAG_HISTORY_GRACE)
        with self.lock:
            if not self.valid:return
            states=dict(self.states);events=list(self.events)
            for channel,status in observed.items():
                if status is None:continue  # no false outage on service startup
                before=states.get(channel)
                previous=before["status"] if before else None
                if previous==status:continue
                elapsed=None
                # Interval between observed failure and recovery, not exact outage length.
                if before and previous in DIAG_FAULT[channel] and status==DIAG_GOOD[channel] and now>=before["since"]:
                    elapsed=now-before["since"]
                since=before["since"] if before and previous in DIAG_FAULT[channel] and status in DIAG_FAULT[channel] and now>=before["since"] else now
                states[channel]={"status":status,"since":since}
                events.append({"channel":channel,"previous":previous,"status":status,"time":now,"elapsed":elapsed})
            if len(events)==len(self.events):return
            events=events[-DIAG_HISTORY_MAX:]
            try:atomic(DIAG_HISTORY_FILE,json.dumps({"version":1,"states":states,"events":events},separators=(",",":")))
            except OSError:
                # A logging failure must never interfere with SIP/cloud operations.
                self.valid=False
                return
            self.states=states
            self.events=events

    def snapshot(self):
        with self.lock:
            return {"valid":self.valid,"limit":DIAG_HISTORY_MAX,
                    "events":[dict(e) for e in reversed(self.events)]}

DIAG_HISTORY=DiagnosticHistory()

def diagnostic_history_worker():
    while True:
        try:
            # Read existing observations only; never perform additional probes.
            if LOCK.acquire(blocking=False):
                try:
                    ip=setup_settings(config(CFG.read_text()))["ip"]
                    trust=vto_trust(ip)
                finally:LOCK.release()
                DIAG_HISTORY.observe(CONNECTIVITY.snapshot(ip),CLOUD.snapshot(ip,trust))
        except Exception:
            pass  # no raw exception or effect on the SIP service
        time.sleep(DIAG_HISTORY_INTERVAL)

def report_time(epoch):
    if not diagnostic_epoch(epoch):return "Non disponible"
    return time.strftime("%Y-%m-%d %H:%M:%S UTC",time.gmtime(epoch))

def report_duration(seconds):
    if type(seconds) is not int or seconds<0:return "Non disponible"
    return f"{seconds//86400} j {(seconds%86400)//3600:02d} h {(seconds%3600)//60:02d} min {seconds%60:02d} s"

def report_ipv4(value):
    try:return str(ipaddress.IPv4Address(value)) if isinstance(value,str) else "Non disponible"
    except (ValueError,TypeError):return "Non disponible"

def report_number(value,unit=""):
    if type(value) not in (int,float) or not 0<=value<10**13:return "Non disponible"
    return f"{value}{unit}"

# Only messages generated by the SIP monitor, with numeric counts, are exported.
# The report is assembled from an allowlist, not from configuration or raw logs.
SIP_EVENT_PATTERNS=(
    r"Réparation automatique (?:activée|désactivée)\.",
    r"Inscriptions stables depuis trois minutes : compteur de tentatives réinitialisé\.",
    r"[0-9]+/[0-9]+ comptes inscrits ; port HTTPS VTO joignable\. Test DMSS indépendant\.",
    r"Service SIP non activé au démarrage : aucune réparation\.",
    r"Port HTTPS du VTO non joignable : aucun redémarrage SIP\.",
    r"État des inscriptions non confirmé : aucune réparation automatique\.",
    r"(?:Service SIP arrêté\.|[0-9]+/[0-9]+ comptes inscrits\.) (?:Incident en cours d'observation\.|Intervention automatique désactivée\.|Limite atteinte : diagnostic manuel nécessaire\.|Attente avant une nouvelle tentative\.)",
    r"Appel en cours ou état des appels inconnu : redémarrage reporté\.",
    r"(?:Redémarrage|Démarrage) SIP automatique tenté\.",
    r"Intervention SIP non confirmée\. Vérification différée\.",
    r"Service SIP lancé ; inscriptions à vérifier après stabilisation\.",
    r"Contrôle SIP impossible : aucune réparation automatique\."
)

def report_sip_event(event):
    message=event.get("message","")
    return message if isinstance(message,str) and any(re.fullmatch(p,message) for p in SIP_EVENT_PATTERNS) else "Événement SIP non standard (détail omis)."

def diagnostic_report(d,now=None):
    """Human-readable support report without passwords, usernames, room numbers,
    hashes, MAC/serial, call content, raw configuration or external addresses."""
    now=int(time.time()) if now is None else now
    svc=d["service"];m=d["monitor"];n=d["network"];hw=d["hardware"]
    c=d["connectivity"];cloud=d["cloud"];hist=d["diagnostic_history"]
    local=c["local"];internet=c["internet"]
    states=diagnostic_states(c,cloud)
    rooms=d["rooms"]
    yes=sum(r.get("registered") is True for r in rooms)
    no=sum(r.get("registered") is False for r in rooms)
    interface=n.get("interface")
    if not isinstance(interface,str) or not re.fullmatch(r"[a-zA-Z0-9_.:-]{1,32}",interface):interface="Non disponible"
    mode=n.get("mode")
    if mode not in ("DHCP","IP fixe","Non déterminé","DHCP (détecté)","IP fixe (dhcpcd)","IP fixe (en test)","DHCP (en test)"):mode="Non déterminé"
    route={"ready":"Prête","down":"Indisponible","unknown":"Non confirmée"}.get(local.get("local"),"Non confirmée")
    reach="Joignable" if local.get("vto") is True else "Non joignable" if local.get("vto") is False else "Non vérifié"
    lines=[
        "InterLink — Rapport de diagnostic",
        "="*48,
        f"Version : {APP_VERSION}",f"Rapport généré : {report_time(now)}",
        "Horaires en UTC. Les états sont des observations, pas une preuve de réception DMSS.",
        "Ce rapport contient les adresses IPv4 techniques. Vérifier avant transmission.",
        "",
        "1. BOÎTIER ET RÉSEAU",
        f"Temps depuis le démarrage : {report_duration(hw.get('uptime'))}",
        f"RAM utilisée / totale : {report_number(hw.get('ram_used'),' Mio')} / {report_number(hw.get('ram_total'),' Mio')}",
        f"Disque utilisé / total : {report_number(hw.get('disk_used'),' Gio')} / {report_number(hw.get('disk_total'),' Gio')}",
        f"CPU : {report_number(hw.get('cpu_pct'),' %')}",
        f"Température : {report_number(hw.get('temperature'),' °C')}",
        f"Interface : {interface}",f"Mode IPv4 : {mode}",
        f"IPv4 InterLink : {report_ipv4(n.get('ip'))}",f"Masque : {report_ipv4(n.get('mask'))}",f"Passerelle : {report_ipv4(n.get('gateway'))}",
        f"IPv4 VTO : {report_ipv4(d.get('ip'))}",f"Port SIP UDP : {report_number(d.get('port'))}",
        f"Route locale : {route}",f"Port HTTPS VTO : {reach}",
        f"Dernière observation locale : {report_time(local.get('time'))}",
        "",
        "2. INTERNET ET CLOUD VTO",
        *[f"{DIAG_CHANNELS[ch]} : {DIAG_LABELS[ch][status]}" for ch,status in states.items()],
        f"Dernier test Internet : {report_time(internet.get('time'))}",
        f"Dernière lecture cloud confirmée : {report_time(cloud.get('last_check'))}",
        "Internet non confirmé ne signifie pas nécessairement qu'Internet est coupé.",
        "Une panne Internet/cloud ne déclenche pas de réparation SIP.",
        "",
        "3. SERVICE SIP",
        f"Service : {'Actif' if svc.get('active') else 'Arrêté ou non actif'}",
        f"Démarrage automatique : {'Activé' if svc.get('enabled') else 'Non confirmé'}",
        f"Mémoire du service : {report_number(svc.get('memory'),' Mio')}",
        f"Comptes configurés : {len(rooms)}",f"Enregistrés : {yes} ; non enregistrés : {no} ; inconnus : {len(rooms)-yes-no}",
        f"Réparation automatique : {'Activée' if m.get('auto') else 'Désactivée ou bloquée'}",
        f"Tentatives par incident : {report_number(m.get('attempts'))} / {report_number(m.get('max_attempts'))}",
        f"Dernier contrôle SIP : {report_time(m.get('last_check'))}",
        "",
        "4. HISTORIQUE INTERNET ET CLOUD (du plus récent au plus ancien)",
        "Les intervalles de défaut sont estimés entre les constats ; ils peuvent inclure une interruption de surveillance.",
    ]
    if not hist["valid"]:lines.append("Attention : journal indisponible ou incomplet (erreur de stockage).")
    if not hist["events"]:lines.append("Aucun événement enregistré.")
    for e in hist["events"]:
        ch=e["channel"];before=DIAG_LABELS[ch][e["previous"]] if e["previous"] else "Premier constat"
        label=DIAG_LABELS[ch][e["status"]]
        suffix=f" (intervalle de défaut observé : {report_duration(e['elapsed'])})" if e["elapsed"] is not None else ""
        lines.append(f"{report_time(e['time'])} | {DIAG_CHANNELS[ch]} | {before} → {label}{suffix}")
    lines.extend(["","5. HISTORIQUE SIP (du plus récent au plus ancien)"])
    if not m.get("valid"):lines.append("Attention : journal SIP indisponible ou incomplet.")
    if not m.get("events"):lines.append("Aucun événement enregistré.")
    for e in m.get("events",[]):lines.append(f"{report_time(e.get('time'))} | {report_sip_event(e)}")
    lines.extend(["","6. VALIDATION MANUELLE","Tester un appel DMSS réel vers chaque logement, puis vérifier l'ouverture si applicable.",
                  "Aucune donnée d'authentification, aucun contenu d'appel ni numéro de chambre n'est inclus."])
    return "\n".join(lines)+"\n"

def box_power(operation,data):
    if operation not in ("reboot","poweroff") or not isinstance(data,dict) or data.get("confirm")!=operation.upper():
        raise ValueError("Confirmation nécessaire.")
    if not sip_idle():raise ValueError("Un appel est en cours ou son état ne peut pas être vérifié. Aucune commande envoyée.")
    try:
        subprocess.run(["/usr/bin/sudo","-n",SYSCTL,operation],check=True,timeout=15,
                       stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
    except (OSError,subprocess.SubprocessError):
        raise RuntimeError("Commande non confirmée. Vérifiez les autorisations de maintenance et l'état du boîtier.") from None
    return {"accepted":True,"operation":operation}

def current():
    result=setup_settings(config(CFG.read_text()))
    result["setup_required"]=not bool(result["rooms"])
    result["setup_completed"]=setup_completed(result)
    result["setup_gate"]=setup_gate(result)
    result["vto"]=vto_trust(result["ip"])
    result["version"]=APP_VERSION
    result["update"]=update_state()
    result["service"]=sysinfo()
    result["monitor"]=MONITOR.snapshot()
    CONNECTIVITY.request_target(result["ip"])
    result["connectivity"]=CONNECTIVITY.snapshot(result["ip"])
    result["cloud"]=CLOUD.snapshot(result["ip"],result["vto"])
    result["diagnostic_history"]=DIAG_HISTORY.snapshot()
    result["backup"]=BACKUP.exists()
    result["auto_backup"]=AUTO_BACKUP.snapshot()
    result["recovery_pending"]=recovery_public()
    result["hardware"]=hardware()
    result["network"]=network_info(result["ip"])
    states=sip_status() if result["service"]["active"] and result["rooms"] else {}
    for room in result["rooms"]:
        room["registered"]=states.get(room["room"])
    result["live"]=any(r["registered"] is not None for r in result["rooms"])
    return result

def update_state():
    try:
        status=json.loads(UPDATE_STATUS.read_text())
        if status.get("status")=="running" and not UPDATE_REQUEST.exists():
            try:
                running=subprocess.run([SYSCTL,"show",UPDATE_UNIT,"--property=ActiveState","--value"],
                                       capture_output=True,text=True,check=True,timeout=3).stdout.strip()
                if running in ("inactive","failed"):
                    status={"status":"failed","message":"Mise à jour interrompue. Vérifiez la version et le service web depuis SSH."}
            except (OSError,subprocess.SubprocessError): pass
        return {"available":True,"status":status.get("status","ready"),"message":status.get("message","")}
    except (OSError,ValueError,TypeError):
        return {"available":False,"status":"unavailable","message":"Module de mise à jour non installé."}

def version_tuple(text):
    if not isinstance(text,str) or not re.fullmatch(r"[0-9]{1,4}(?:\.[0-9]{1,4}){1,3}",text): raise ValueError("Version du fichier invalide.")
    parts=[int(x) for x in text.split(".")]
    return tuple(parts+[0]*(4-len(parts)))

def queue_update(data):
    if not update_state()["available"]:
        raise ValueError("Le module de mise à jour doit être installé une première fois par SSH.")
    if not isinstance(data,dict): raise ValueError("Fichier incorrect.")
    try: checksum=fingerprint(data.get("sha256"))
    except ValueError: raise ValueError("Empreinte SHA-256 du fichier de mise à jour incorrecte.") from None
    password=data.get("admin_password")
    if not isinstance(password,str) or not 1<=len(password)<=512: raise ValueError("Renseignez votre mot de passe administrateur InterLink.")
    auth=json.loads(CREDENTIALS.read_text())
    digest=hashlib.pbkdf2_hmac("sha256",password.encode(),bytes.fromhex(auth["salt"]),auth["rounds"]).hex()
    if not hmac.compare_digest(digest,auth["hash"]): raise ValueError("Mot de passe administrateur InterLink incorrect.")
    encoded=data.get("file")
    if not isinstance(encoded,str) or len(encoded)>((UPDATE_MAX+2)//3)*4:
        raise ValueError("Fichier trop volumineux (1 Mio maximum).")
    try: content=base64.b64decode(encoded,validate=True)
    except (ValueError,TypeError): raise ValueError("Fichier non valide.")
    if not 0<len(content)<=UPDATE_MAX or not hmac.compare_digest(hashlib.sha256(content).hexdigest().upper(),checksum): raise ValueError("L'empreinte du fichier ne correspond pas à celle fournie.")
    try:
        source=content.decode("utf-8")
        compile(source,"vto-admin.py","exec")  # syntaxe uniquement, aucun lancement
        match=re.search(r'^APP_VERSION\s*=\s*"([0-9.]+)"\s*$',source,re.M)
        if not match or version_tuple(match.group(1))<=version_tuple(APP_VERSION): raise ValueError
    except (UnicodeError,SyntaxError,ValueError): raise ValueError("Le fichier doit être une version InterLink plus récente et valide.")
    running=subprocess.run([SYSCTL,"show",UPDATE_UNIT,"--property=ActiveState","--value"],capture_output=True,text=True,check=True,timeout=8).stdout.strip()
    if running not in ("inactive","failed") or UPDATE_REQUEST.exists(): raise ValueError("Une mise à jour est déjà en cours ou en attente.")
    atomic(UPDATE_REQUEST,json.dumps({"file":encoded,"sha256":checksum,"admin_password":password,"version":match.group(1)}))
    try:
        subprocess.run(["/usr/bin/sudo","-n",SYSCTL,"--no-block","start",UPDATE_UNIT],check=True,timeout=10,
                       stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
    except Exception:
        UPDATE_REQUEST.unlink(missing_ok=True)
        raise RuntimeError("Impossible de démarrer le module de mise à jour.")
    return {"queued":True,"version":match.group(1)}

def update_busy():
    # De la mise en file jusqu'à la fin du redémarrage web, aucune autre écriture SIP.
    return UPDATE_REQUEST.exists() or update_state()["status"]=="running"


def apply(data=None, restore=False, imported=None, initial_only=False):
    with LOCK:
        raw=CFG.read_text()
        try:initial=not bool(setup_settings(config(raw))["rooms"])
        except (ValueError,configparser.Error):
            if not restore:raise
            initial=False  # existing backup restore can repair a malformed profile
        if initial_only and not initial:raise ValueError("Première installation déjà effectuée : aucun compte remplacé.")
        initial_was_active=sysinfo()["active"] if initial else None
        if restore:
            if not BACKUP.is_file(): raise ValueError("Aucune sauvegarde disponible.")
            desired=BACKUP.read_text()
            extract(config(desired))
        else:
            build(raw,data,imported) # vérifier avant d'interrompre le service
        previous_backup=BACKUP.read_text() if BACKUP.exists() else None
        stopped_raw=None
        backup_changed=False
        config_changed=False
        try:
            stop_sip()
            stopped_raw=CFG.read_text() # Linphone peut écrire sa configuration à l'arrêt
            if initial and setup_settings(config(stopped_raw))["rooms"]:
                raise RuntimeError("Configuration SIP modifiée durant la préparation.")
            desired=desired if restore else build(stopped_raw,data,imported)
            if not initial:
                backup_changed=True
                atomic(BACKUP,stopped_raw)
            SETUP_COMPLETE_FILE.unlink(missing_ok=True)
            config_changed=True
            atomic(CFG,desired)
            start_sip()
        except Exception:
            # Même si l'arrêt initial échoue, tenter de rétablir le service.
            # Ne jamais écraser une configuration tenue ouverte par Linphone.
            try:
                if config_changed:
                    stop_sip()
                    atomic(CFG,stopped_raw)
                if backup_changed:
                    if previous_backup is None: BACKUP.unlink(missing_ok=True)
                    else: atomic(BACKUP,previous_backup)
            except Exception:
                active=recover_sip()
                raise RuntimeError("Restauration non confirmée. Service SIP "+("actif" if active else "à vérifier")+" ; contrôle les chambres depuis SSH.")
            if initial and not initial_was_active:
                if not stopped():raise RuntimeError("Configuration précédente conservée ; vérifiez l'état SIP.")
            elif not recover_sip():
                raise RuntimeError("Configuration précédente conservée, mais service SIP non rétabli. Vérifiez depuis SSH.")
            raise RuntimeError("Modification annulée : ancienne configuration rétablie.")
        return current()

SETUP_COMPLETE_FILE=STATE/"installation-complete.json"
SETUP_GATE_FILE=STATE/"installation-parcours.json"

def setup_gate(settings):
    try:
        data=json.loads(SETUP_GATE_FILE.read_text())
        if data.get("status") in ("active","cancelled","complete"):return data["status"]
    except (OSError,ValueError,AttributeError):pass
    status="complete" if settings["rooms"] else "active"
    # Upgrade of an existing configured box does not force the new wizard.
    atomic(SETUP_GATE_FILE,json.dumps({"status":status}))
    return status

def setup_gate_change(data):
    if not isinstance(data,dict) or data.get("status") not in ("active","cancelled"):
        raise ValueError("Action d'installation incorrecte.")
    atomic(SETUP_GATE_FILE,json.dumps({"status":data["status"]}))
    return current()

def setup_signature(settings):
    # This digest only binds a manual test to the current endpoint/room set.
    # It is not an authentication hash.
    return hashlib.sha256(json.dumps([settings["ip"],settings["port"],sorted(r["room"] for r in settings["rooms"])],separators=(",",":")).encode()).hexdigest()

def setup_completed(settings):
    if not settings["rooms"]:return None
    try:
        if SETUP_COMPLETE_FILE.stat().st_size>4096:return None
        stamp=json.loads(SETUP_COMPLETE_FILE.read_text())
        if stamp.get("signature")==setup_signature(settings) and diagnostic_epoch(stamp.get("time")):return stamp["time"]
    except (OSError,ValueError,TypeError,AttributeError):pass
    return None

def setup_finish(data):
    if not isinstance(data,dict) or data.get("dmss_tested") is not True or data.get("door_tested") is not True:
        raise ValueError("Confirmez les tests manuels DMSS et ouverture (si raccordée).")
    result=current()
    if not result["rooms"] or not result["service"]["active"] or not result["service"]["enabled"] or not all(r.get("registered") is True for r in result["rooms"]):
        raise ValueError("Tous les comptes SIP doivent être enregistrés et le démarrage automatique actif.")
    if not setup_automations_ready(result):
        raise ValueError("Configurez la surveillance cloud, la réparation et la sauvegarde automatiques à l’étape Portier VTO.")
    if data.get("rooms")!=[r["room"] for r in result["rooms"]] or data.get("ip")!=result["ip"] or data.get("port")!=result["port"]:
        raise ValueError("La configuration a changé. Actualisez et refaites les tests.")
    now=int(time.time())
    atomic(SETUP_COMPLETE_FILE,json.dumps({"signature":setup_signature(result),"time":now}))
    result["setup_completed"]=now
    atomic(SETUP_GATE_FILE,json.dumps({"status":"complete"}))
    result["setup_gate"]="complete"
    return result

def setup_target(data):
    if not isinstance(data,dict):raise ValueError("Demande d'installation incorrecte.")
    try:
        ip=ipaddress.IPv4Address(str(data.get("ip","")))
        port=int(data.get("port",5060))
    except (ValueError,TypeError):
        raise ValueError("Adresse IPv4 ou port SIP incorrect.") from None
    if not ip.is_private or ip.is_loopback or ip.is_link_local or ip.is_unspecified or ip.is_multicast or ip.is_reserved or not 1<=port<=65535:
        raise ValueError("Renseignez l'IPv4 privée du VTO et un port SIP valide.")
    return str(ip),port

VTO_DISCOVERY_GROUP=("239.255.255.251",37810)
VTO_DISCOVERY_LAST=None
VTO_DISCOVERY_SECONDS=6
VTO_DISCOVERY_LIMIT=32
VTO_MODEL=re.compile(r"(?:DHI?-)?VTO[0-9][A-Za-z0-9._-]{0,62}",re.I)

def vto_discovery_interface():
    """Prefer the commissioned LAN interface, never a browser-supplied target."""
    plan=discovery_plan()
    if plan:
        interface=discovery_address(plan)
        if interface is not None:return plan["device"],interface
        raise ValueError("Interface locale du boîtier InterLink indisponible. Vérifiez le réseau ou saisissez l'adresse du VTO manuellement.")
    choices=[]
    for link in ip_json("-4","addr","show","scope","global"):
        if "UP" not in link.get("flags",[]):continue
        try:device=discovery_device(link.get("ifname"))
        except ValueError:continue
        for a in link.get("addr_info",[]):
            if a.get("family")!="inet" or a.get("scope")!="global":continue
            try:choices.append((device,lan_interface(f"{a['local']}/{a['prefixlen']}")))
            except (ValueError,KeyError):continue
    if len(choices)!=1:
        raise ValueError("Réseau local non déterminé de façon certaine. Saisissez l'adresse du VTO manuellement.")
    return choices[0]

def vto_discovery_packet():
    # Dahua DHIP discovery: a single, unauthenticated local multicast query.
    body=json.dumps({"method":"DHDiscover.search","params":{"mac":"","uni":1}},
                    separators=(",",":")).encode()
    return struct.pack("<I4s6I",32,b"DHIP",0,0,len(body),0,len(body),0)+body

def vto_discovery_candidate(packet,peer,interface):
    """Return only minimal, unverified metadata from a same-subnet VTO reply."""
    try:
        ip=ipaddress.IPv4Address(peer[0])
        net=interface.network
        if ip not in net or ip in (net.network_address,net.broadcast_address,interface.ip):
            return None
        if not 32<len(packet)<=16384:return None
        header=struct.unpack_from("<I4s6I",packet)
        if header[0]!=32 or header[1]!=b"DHIP" or header[4]!=header[6] or header[4]!=len(packet)-32:return None
        message=json.loads(packet[32:].rstrip(b"\x00").decode("utf-8"))
        if message.get("method")!="client.notifyDevInfo":return None
        info=message.get("params",{}).get("deviceInfo",{})
        model=info.get("DeviceType","")
        kind=info.get("DeviceClass","")
        if not isinstance(model,str) or not isinstance(kind,str):return None
        if VTO_MODEL.fullmatch(model):
            pass
        elif kind.upper()=="VTO" and not model:
            model="VTO"
        else:return None
        # The packet source, not a possibly unrelated advertised address,
        # is the candidate. A conflicting advertised IPv4 is not accepted.
        advertised=info.get("IPv4Address",{})
        if not isinstance(advertised,dict):return None
        value=advertised.get("IPAddress")
        if value and ipaddress.IPv4Address(value)!=ip:return None
        return {"ip":str(ip),"model":model}
    except (ValueError,TypeError,AttributeError,IndexError,struct.error,RecursionError):
        return None

def vto_discover(data):
    global VTO_DISCOVERY_LAST
    if data!={}:raise ValueError("Demande de recherche locale incorrecte.")
    now=time.monotonic()
    if VTO_DISCOVERY_LAST is not None and now-VTO_DISCOVERY_LAST<10:
        raise ValueError("Attendez quelques secondes avant de relancer la recherche.")
    device,interface=vto_discovery_interface()
    VTO_DISCOVERY_LAST=time.monotonic()
    candidates={}
    try:
        with socket.socket(socket.AF_INET,socket.SOCK_DGRAM,socket.IPPROTO_UDP) as sock:
            addr=str(interface.ip)
            sock.setsockopt(socket.SOL_SOCKET,socket.SO_BROADCAST,1)
            try:sock.bind(("",VTO_DISCOVERY_GROUP[1]))
            except OSError:sock.bind((addr,0))
            sock.setsockopt(socket.IPPROTO_IP,socket.IP_MULTICAST_IF,socket.inet_aton(addr))
            sock.setsockopt(socket.IPPROTO_IP,socket.IP_MULTICAST_TTL,1)
            sock.setsockopt(socket.IPPROTO_IP,socket.IP_MULTICAST_LOOP,0)
            packet=vto_discovery_packet()
            try:sock.setsockopt(socket.IPPROTO_IP,socket.IP_ADD_MEMBERSHIP,socket.inet_aton(VTO_DISCOVERY_GROUP[0])+socket.inet_aton(addr))
            except OSError:pass
            sent=False
            for destination in (VTO_DISCOVERY_GROUP,(str(interface.network.broadcast_address),VTO_DISCOVERY_GROUP[1])):
                try:sock.sendto(packet,destination);sent=True
                except OSError:pass
            if not sent:raise OSError("Recherche locale indisponible")
            deadline=time.monotonic()+VTO_DISCOVERY_SECONDS
            for _ in range(128):
                remaining=deadline-time.monotonic()
                if remaining<=0:break
                sock.settimeout(remaining)
                try:packet,peer=sock.recvfrom(16385)
                except socket.timeout:break
                found=vto_discovery_candidate(packet,peer,interface)
                if found:
                    candidates[found["ip"]]=found
                    if len(candidates)>=VTO_DISCOVERY_LIMIT:break
    except OSError:
        raise RuntimeError("Recherche locale indisponible. Vérifiez le réseau ou saisissez l'adresse du VTO manuellement.") from None
    try:
        known=setup_settings(config(CFG.read_text()))["ip"]
        if known and ipaddress.IPv4Address(known) in interface.network and known not in candidates and vto_reachable(known):
            candidates[known]={"ip":known,"model":"VTO configuré · HTTPS joignable"}
    except (OSError,ValueError,configparser.Error):pass
    possible=[]
    if not candidates and interface.network.prefixlen>=24:
        from concurrent.futures import ThreadPoolExecutor
        addresses=[str(a) for a in interface.network.hosts() if a!=interface.ip]
        def probe(address):
            try:
                with socket.create_connection((address,443),timeout=0.45):return address
            except OSError:return None
        with ThreadPoolExecutor(max_workers=24) as executor:
            possible=[{"ip":a,"model":"Appareil HTTPS non identifié"} for a in executor.map(probe,addresses) if a][:VTO_DISCOVERY_LIMIT]
    return {"interface":device,"address":str(interface),
            "devices":sorted(candidates.values(),key=lambda d:ipaddress.IPv4Address(d["ip"])),"possible":possible}

def setup_certificate(data):
    """Get an *untrusted candidate* fingerprint, without HTTP or credentials."""
    ip,_=setup_target(data)
    existing=setup_settings(config(CFG.read_text()))
    if existing["rooms"] and ip!=existing["ip"]:
        raise ValueError("Un VTO est déjà configuré : utilisez Logements pour changer son adresse.")
    ctx=ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
    ctx.minimum_version=ssl.TLSVersion.TLSv1_2
    ctx.check_hostname=False
    ctx.verify_mode=ssl.CERT_NONE
    try:
        with socket.create_connection((ip,443),timeout=5) as conn:
            with ctx.wrap_socket(conn,server_hostname=ip) as tls:
                cert=tls.getpeercert(binary_form=True)
        if not cert:raise ValueError
        return {"ip":ip,"fingerprint":hashlib.sha256(cert).hexdigest().upper()}
    except (OSError,ValueError):
        raise RuntimeError("Certificat HTTPS du VTO non accessible. Vérifiez son adresse et le port 443.") from None

# Reprise expérimentale par RPC chiffré, validée sur VTO6631Q-WP.
# Ne pas étendre le client de surveillance cloud aux écritures.
RECOVERY_PENDING=STATE/"reprise-sip.json"
RECOVERY_CONTACT=set("Channel FamilyName FirstName GroupNumber NickName Notes RegisterType Type VTHPassword VTLongNumber VTMiddleNumber VTNetAddress VTOBuilding VTOPosition VTOUnit VTShortNumber".split())
RECOVERY_FRONT=set("Address CenterNumber DefaultGateway Enable IsMainVTO LockNumber MachineAddress MiddleNumber Password Port SN SipIp SipPassword SipPort SipServerType SipUsername SubnetMask Type Username".split())
RECOVERY_NUMBERS=("VTShortNumber","VTMiddleNumber","VTLongNumber")
RECOVERY_ALPHABET="abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789"

def recovery_crypto():
    try:
        from cryptography.hazmat.primitives.asymmetric import padding,rsa
        from cryptography.hazmat.primitives.ciphers import Cipher,algorithms,modes
    except ImportError:
        raise ValueError("Module de reprise absent : installez le paquet Debian python3-cryptography.") from None
    return padding,rsa,Cipher,algorithms,modes

def recovery_json(value):
    return json.dumps(value,ensure_ascii=False,separators=(",",":")).encode("utf-8")

def recovery_aes(key,raw,decrypt=False):
    _,_,Cipher,algorithms,modes=recovery_crypto()
    if len(key)!=32 or (decrypt and (not raw or len(raw)%16)):raise ValueError("Message chiffré non reconnu.")
    if not decrypt:raw+=b"\0"*((-len(raw))%16)
    cipher=Cipher(algorithms.AES(key),modes.CBC(b"0"*16))
    op=cipher.decryptor() if decrypt else cipher.encryptor()
    return op.update(raw)+op.finalize()

class RecoveryVto:
    """Transport indépendant, authentification existante et HTTP épinglé."""
    def __init__(self,ip,pin,user,password):
        recovery_crypto()
        self.rpc=VtoRpcClient(ip,pin,user)
        self.token=None
        self.pub=None
        self.rpc.login(password=password)
    def close(self):self.rpc.close()
    def plain(self,method,params):
        if method not in ("Security.getEncryptInfo","TalkDevManager.startFind","TalkDevManager.stopFind","system.multiSec"):
            raise ValueError("Méthode hors reprise.")
        self.rpc.counter+=1
        identifier=self.rpc.counter
        payload={"method":method,"params":params,"id":identifier,"session":self.rpc.session}
        request=urllib.request.Request(f"https://{self.rpc.ip}/RPC2",data=recovery_json(payload),headers={"Content-Type":"application/json"})
        try:
            with self.rpc.opener.open(request,timeout=10) as response:raw=response.read(2000001)
            if len(raw)>2000000:raise ValueError
            result=json.loads(raw)
        except (OSError,ValueError,TypeError,urllib.error.URLError,http.client.HTTPException):
            raise RuntimeError(f"Échange VTO non confirmé ({method}).") from None
        if not isinstance(result,dict) or result.get("id")!=identifier or result.get("result") is not True:
            err=result.get("error") if isinstance(result,dict) else None
            code=err.get("code") if isinstance(err,dict) else None
            raise RuntimeError(f"Commande VTO refusée ou non reconnue ({method}, code {code if type(code) is int else 'non fourni'}).")
        return result.get("params")
    def initialize(self):
        params=self.plain("Security.getEncryptInfo",{})
        if not isinstance(params,dict):raise ValueError("Chiffrement VTO non reconnu.")
        supported=params.get("cipher")
        if isinstance(supported,str):supported=[supported]
        pub=params.get("pub")
        if not isinstance(supported,list) or not any(x in ("RPAC","RPAC-256") for x in supported) or not isinstance(pub,str) or len(pub)>4000:
            raise ValueError("RPAC-256 non reconnu sur ce firmware.")
        parts=dict(re.findall(r"(?:^|,)\s*([NE]):\s*([0-9A-Fa-f]+)\s*(?=,|$)",pub))
        if set(parts)!={"N","E"}:raise ValueError("Clé publique RSA non reconnue.")
        n,e=int(parts["N"],16),int(parts["E"],16)
        if not 2048<=n.bit_length()<=4096 or e not in (3,65537):raise ValueError("Clé RSA incompatible.")
        _,rsa,*_=recovery_crypto()
        self.pub=rsa.RSAPublicNumbers(e,n).public_key()
    def secure(self,method,params):
        if method not in ("TalkDevManager.dofind","TalkDevManager.updateMulti") or self.pub is None:
            raise ValueError("Méthode chiffrée hors reprise.")
        self.rpc.counter+=1
        ident=self.rpc.counter
        inner=[{"id":ident,"session":self.rpc.session,"method":method,"params":params}]
        key="".join(secrets.choice(RECOVERY_ALPHABET) for _ in range(32)).encode("ascii")
        padding,*_=recovery_crypto()
        outer=self.plain("system.multiSec",{"cipher":"RPAC-256","salt":self.pub.encrypt(key,padding.PKCS1v15()).hex(),
                         "content":b64(recovery_aes(key,recovery_json(inner)))})
        try:
            content=outer["content"]
            if not isinstance(content,str) or len(content)>2000000:raise ValueError
            answer=json.loads(recovery_aes(key,base64.b64decode(content,validate=True),True).rstrip(b"\0").decode("utf-8"))
            if not isinstance(answer,list) or len(answer)!=1 or not isinstance(answer[0],dict):raise ValueError
            answer=answer[0]
            if answer.get("id")!=ident or answer.get("result") is not True:raise ValueError
        except (ValueError,TypeError,KeyError,UnicodeError):
            raise RuntimeError("Réponse chiffrée VTO non confirmée. Ne pas réessayer automatiquement.") from None
        return answer.get("params")
    def records(self):
        p=self.plain("TalkDevManager.startFind",{"Condition":{}})
        if not isinstance(p,dict) or type(p.get("Token")) is not int:raise RuntimeError("Recherche VTO non reconnue.")
        token=p["Token"]
        try:
            total=p.get("Total")
            if type(total) is not int or not 0<=total<=100:raise ValueError("Nombre de fiches hors limite du prototype (100).")
            records=[]
            while len(records)<total:
                count=min(20,total-len(records))
                page=self.secure("TalkDevManager.dofind",{"Token":token,"Offset":len(records),"Count":count})
                rows=page.get("Info") if isinstance(page,dict) else None
                if not isinstance(rows,list) or not 1<=len(rows)<=count:raise RuntimeError("Lecture de la liste incomplète.")
                records.extend(rows)
            recovery_index(records)
            return records
        finally:
            self.plain("TalkDevManager.stopFind",{"Token":token})

def recovery_info(r):
    if not isinstance(r,dict):raise ValueError("Fiche VTO non reconnue.")
    for name in ("Info","DevInfo"):
        if isinstance(r.get(name),dict):return r[name]
    return r

def recovery_contact(r):
    c=recovery_info(r).get("ContactInfo")
    if not isinstance(c,dict):raise ValueError("Fiche sans ContactInfo.")
    return c

def recovery_index(rows):
    out={}
    for r in rows:
        rec=r.get("RecNo") if isinstance(r,dict) else None
        if type(rec) is not int or rec<0 or rec in out:raise ValueError("Identifiant de logement absent ou en double.")
        recovery_contact(r)
        out[rec]=r
    return out

def recovery_target(rows,room,recno):
    recovery_index(rows)
    matches=[r for r in rows if any(recovery_contact(r).get(k)==room for k in RECOVERY_NUMBERS)]
    if len(matches)!=1 or matches[0].get("RecNo")!=recno:raise ValueError("Chambre absente, modifiée ou en double. Relis le VTO.")
    return matches[0]

def recovery_item(r,room,secret):
    import copy
    i=recovery_info(r);c=recovery_contact(r);f=i.get("FrontDevInfo")
    if (i.get("DevType")!=1 or c.get("Type")!="VTH" or str(c.get("RegisterType","")).lower()!="public"
        or any(c.get(k)!=room for k in RECOVERY_NUMBERS) or not isinstance(f,dict) or f.get("Type")!="VTH"):
        raise ValueError("Profil VTH public non compatible.")
    if not (RECOVERY_CONTACT-{"VTHPassword"})<=set(c) or set(c)-RECOVERY_CONTACT-{"Floors"} or set(f)!=RECOVERY_FRONT:
        raise ValueError("Structure VTO différente de celle validée ; aucune écriture.")
    if c.get("Floors") not in (None,"",[],{}) or any(f.get(k) not in ("",None) for k in ("Password","SipPassword","SipUsername","Username","SN")):
        raise ValueError("Chambre avec droits d'étage ou équipement associé : reprise automatique refusée.")
    c=copy.deepcopy(c);c.pop("Floors",None);c["VTHPassword"]=secret
    return {"RecNo":r["RecNo"],"Info":{"ContactInfo":c,"DevType":i["DevType"],"FrontDevInfo":copy.deepcopy(f)}}

def recovery_signature(rows):
    result={}
    for rec,r in recovery_index(rows).items():
        i=recovery_info(r);c=recovery_contact(r)
        # Exclude network address (registration-dependent) and password fields.
        result[rec]=(i.get("DevType"),{k:v for k,v in c.items() if k not in ("VTNetAddress","VTHPassword")})
    return result

def recovery_settings(data):
    ip,port=setup_target(data)
    settings=setup_settings(config(CFG.read_text()))
    if settings["rooms"] and (settings["ip"],settings["port"])!=(ip,port):
        raise ValueError("Ce boîtier InterLink possède un autre serveur SIP ; aucune reprise.")
    if data.get("pin_confirmed") is not True:raise ValueError("Confirmez la vérification du certificat HTTPS.")
    proposed=fingerprint(data.get("fingerprint"))
    saved=vto_trust(ip).get("fingerprint")
    session=vto_session_info(getattr(VTO_CONTEXT,"token",None))
    if (saved and saved!=proposed) or (session and session["ip"]==ip and session["fingerprint"]!=proposed):
        raise ValueError("Certificat VTO changé : vérifiez son identité indépendamment. Aucune reprise autorisée.")
    pin,user,password=vto_credentials(data,ip)
    return ip,port,pin,user,password,settings

# The group uses the same proven single-record update, with a durable prefix of
# attempted writes. A successful group restarts Linphone only once.
def recovery_batch_validate(d):
    if set(d)!={"kind","ip","port","pin","user","rooms","targets","entries"} or d["kind"]!="batch":raise ValueError
    setup_target(d);fingerprint(d["pin"])
    if not isinstance(d["user"],str) or not re.fullmatch(r"[a-zA-Z0-9_.-]{1,64}",d["user"]):raise ValueError
    for key in ("rooms","targets"):
        a=d[key]
        if not isinstance(a,list) or len(a)>32 or len(a)!=len(set(a)) or any(not isinstance(r,str) or not ROOM.fullmatch(r) for r in a):raise ValueError
    if not 2<=len(d["targets"])<=32 or len(set(d["rooms"]+d["targets"]))>32:raise ValueError
    entries=d["entries"]
    if not isinstance(entries,list) or not 1<=len(entries)<=len(d["targets"]):raise ValueError
    recnos=set()
    for i,e in enumerate(entries):
        if not isinstance(e,dict) or set(e)!={"room","recno","ha1","phase"} or e["room"]!=d["targets"][i]:raise ValueError
        if type(e["recno"]) is not int or e["recno"]<0 or e["recno"] in recnos or not isinstance(e["ha1"],str) or not re.fullmatch(r"[a-f0-9]{32}",e["ha1"]):raise ValueError
        if e["phase"] not in ("confirmed","uncertain") or (e["phase"]=="uncertain" and i!=len(entries)-1):raise ValueError
        recnos.add(e["recno"])
    return d

def recovery_batch_public(d):
    return {"kind":"batch","rooms":[e["room"] for e in d["entries"]],"requested":len(d["targets"]),
            "confirmed":sum(e["phase"]=="confirmed" for e in d["entries"]),
            "uncertain":next((e["room"] for e in d["entries"] if e["phase"]=="uncertain"),None)}

def recovery_batch_local(d):
    recovery_batch_validate(d)
    raw=CFG.read_text();settings=setup_settings(config(raw))
    previous=d["rooms"];expected=previous+[e["room"] for e in d["entries"] if e["room"] not in previous]
    now=[r["room"] for r in settings["rooms"]]
    if now not in (previous,expected) or (now and (settings["ip"],settings["port"])!=(d["ip"],d["port"])):
        raise ValueError("Configuration SIP changée depuis la reprise ; intervention manuelle nécessaire.")
    if now and sysinfo()["active"] and not sip_idle():raise ValueError("Un appel est actif ou son état est inconnu. Réessaie après l'appel.")
    c=config(raw);auth={c[s].get("username"):dict(c[s]) for s in sections(c,"auth_info")}
    for e in d["entries"]:
        r=e["room"];auth[r]={"username":r,"ha1":e["ha1"],"realm":"VDP","domain":r,"algorithm":"MD5"}
    desired={"ip":d["ip"],"port":d["port"],"rooms":[{"room":r} for r in expected]}
    build(raw,desired,imported=auth)
    atomic(VTO_TRUST,json.dumps({"ip":d["ip"],"fingerprint":d["pin"],"username":d["user"]}))
    result=apply(desired,imported=auth)
    RECOVERY_PENDING.unlink(missing_ok=True)
    result["recovery_pending"]=None
    n=len(d["entries"]);total=len(d["targets"])
    result["recovery_message"]=(f"{n}/{total} logement(s) configuré(s) côté InterLink. "
        +("Reprise partielle : les logements non traités restent inchangés. " if n<total else "")
        +( "Une écriture VTO reste non confirmée. " if any(e["phase"]=="uncertain" for e in d["entries"]) else "")
        +"Vérifiez les inscriptions SIP et les appels DMSS.")
    CONNECTIVITY.wake.set();CLOUD.wake.set()
    return result

def recovery_batch_apply(data):
    if recovery_pending():raise ValueError("Une reprise est en attente. Finalise les comptes locaux avant toute nouvelle modification.")
    ip,port,pin,user,password,settings=recovery_settings(data)
    targets=data.get("targets")
    if not isinstance(targets,list) or not 2<=len(targets)<=32 or data.get("confirm")!=f"REPRENDRE {len(targets)} LOGEMENTS":
        raise ValueError("Confirmez les logements sélectionnés.")
    rooms=[];recnos=set()
    for t in targets:
        if not isinstance(t,dict) or set(t)!={"room","recno"} or not isinstance(t["room"],str) or not ROOM.fullmatch(t["room"]) or t["room"] in rooms or type(t["recno"]) is not int or t["recno"]<0 or t["recno"] in recnos:
            raise ValueError("Liste de logements invalide ou en double ; aucune écriture.")
        rooms.append(t["room"]);recnos.add(t["recno"])
    previous=[r["room"] for r in settings["rooms"]]
    if data.get("existing_rooms")!=previous:raise ValueError("Liste SIP modifiée, actualisez.")
    if len(set(previous+rooms))>32:raise ValueError("Limite de 32 comptes atteinte.")
    def idle():
        if previous and sysinfo()["active"] and not sip_idle():raise ValueError("Appel actif ou état inconnu. Reprise suspendue.")
    idle()
    client=RecoveryVto(ip,pin,user,password)
    pending={"kind":"batch","ip":ip,"port":port,"pin":pin,"user":user,"rooms":previous,"targets":rooms,"entries":[]}
    try:
        client.initialize();before=client.records();signature=recovery_signature(before)
        # Validate all selections and local configuration BEFORE the first write.
        secrets_by_room={r:"".join(secrets.choice(RECOVERY_ALPHABET) for _ in range(16)) for r in rooms}
        for t in targets:recovery_item(recovery_target(before,t["room"],t["recno"]),t["room"],secrets_by_room[t["room"]])
        expected=previous+[r for r in rooms if r not in previous]
        desired={"ip":ip,"port":port,"rooms":[{"room":r,**({"password":secrets_by_room[r]} if r in secrets_by_room else {})} for r in expected]}
        build(CFG.read_text(),desired)
        for t in targets:
            idle()
            room=t["room"];secret=secrets_by_room.pop(room);recno=t["recno"]
            item=recovery_item(recovery_target(before,room,recno),room,secret)
            entry={"room":room,"recno":recno,"ha1":hashlib.md5(f"{room}:VDP:{secret}".encode(),usedforsecurity=False).hexdigest(),"phase":"uncertain"}
            pending["entries"].append(entry)
            recovery_batch_validate(pending)
            # Persist the attempted prefix before emitting one command for this record.
            atomic(RECOVERY_PENDING,json.dumps(pending))
            client.secure("TalkDevManager.updateMulti",{"UpdateInfo":[item]})
            after=client.records()
            recovery_target(after,room,recno)
            if recovery_signature(after)!=signature:raise RuntimeError("Fiches VTO modifiées au-delà des champs attendus.")
            entry["phase"]="confirmed";atomic(RECOVERY_PENDING,json.dumps(pending))
            before=after
    except Exception:
        # Never retry remotely or start the next room after an unconfirmed write.
        if RECOVERY_PENDING.exists():
            raise RuntimeError("Reprise groupée interrompue. Vérifiez le résumé et finalisez uniquement les comptes locaux en attente. Aucun nouvel envoi VTO automatique.") from None
        raise
    finally:client.close()
    try:return recovery_batch_local(pending)
    except Exception:raise RuntimeError("Modifications VTO confirmées ; comptes SIP locaux en attente. Utilisez « Finaliser les comptes locaux ».") from None


def recovery_pending():
    if not RECOVERY_PENDING.exists():return None
    try:
        st=RECOVERY_PENDING.lstat()
        if not stat.S_ISREG(st.st_mode) or st.st_uid!=os.geteuid() or st.st_mode&0o077 or st.st_size>8192:raise ValueError
        d=json.loads(RECOVERY_PENDING.read_text())
        if isinstance(d,dict) and d.get("kind")=="batch":return recovery_batch_validate(d)
        if set(d)!={"room","ip","port","recno","ha1","pin","user","rooms","phase"} or d["phase"] not in ("uncertain","confirmed"):raise ValueError
        if not isinstance(d["room"],str) or not ROOM.fullmatch(d["room"]) or not re.fullmatch(r"[a-f0-9]{32}",d["ha1"]):raise ValueError
        setup_target(d);fingerprint(d["pin"])
        if type(d["recno"]) is not int or d["recno"]<0 or not re.fullmatch(r"[a-zA-Z0-9_.-]{1,64}",d["user"]):raise ValueError
        if not isinstance(d["rooms"],list) or len(d["rooms"])>32 or len(d["rooms"])!=len(set(d["rooms"])) or any(not ROOM.fullmatch(r) for r in d["rooms"]):raise ValueError
        return d
    except (ValueError,TypeError,OSError,KeyError):
        raise RuntimeError("Dossier de reprise non valide ; maintenance nécessaire.") from None

def recovery_public():
    try:d=recovery_pending()
    except RuntimeError:return {"blocked":True}
    if d and d.get("kind")=="batch":return recovery_batch_public(d)
    return {"room":d["room"],"phase":d["phase"]} if d else None

def recovery_scan(data):
    ip,port,pin,user,password,settings=recovery_settings(data)
    client=RecoveryVto(ip,pin,user,password)
    try:
        client.initialize();rows=client.records();out=[]
        for r in rows:
            c=recovery_contact(r);room=c.get("VTShortNumber")
            if not isinstance(room,str) or not ROOM.fullmatch(room):continue
            try:
                recovery_target(rows,room,r["RecNo"]);recovery_item(r,room,"")
            except ValueError:continue
            out.append({"room":room,"recno":r["RecNo"],"local":any(s["room"]==room for s in settings["rooms"])})
        return {"rooms":sorted(out,key=lambda r:(int(r["room"]),r["room"])),"total":len(rows),"pending":recovery_public()}
    finally:client.close()

def recovery_local(pending):
    settings=setup_settings(config(CFG.read_text()))
    previous=pending["rooms"]
    expected=previous if pending["room"] in previous else previous+[pending["room"]]
    now=[r["room"] for r in settings["rooms"]]
    if now not in (previous,expected) or (now and (settings["ip"],settings["port"])!=(pending["ip"],pending["port"])):
        raise ValueError("Configuration SIP changée depuis la reprise ; intervention manuelle nécessaire.")
    if now and sysinfo()["active"] and not sip_idle():raise ValueError("Un appel est actif ou son état est inconnu. Réessaie après l'appel.")
    c=config(CFG.read_text())
    auth={c[s].get("username"):dict(c[s]) for s in sections(c,"auth_info")}
    room=pending["room"]
    auth[room]={"username":room,"ha1":pending["ha1"],"realm":"VDP","domain":room,"algorithm":"MD5"}
    desired={"ip":pending["ip"],"port":pending["port"],"rooms":[{"room":r} for r in expected]}
    build(CFG.read_text(),desired,imported=auth)
    atomic(VTO_TRUST,json.dumps({"ip":pending["ip"],"fingerprint":pending["pin"],"username":pending["user"]}))
    result=apply(desired,imported=auth)
    RECOVERY_PENDING.unlink(missing_ok=True)
    result["recovery_pending"]=None
    result["recovery_message"]=f"Chambre {room} configurée côté InterLink. Vérifiez son inscription SIP puis testez DMSS."
    CONNECTIVITY.wake.set();CLOUD.wake.set()
    return result

def recovery_apply(data):
    if recovery_pending():raise ValueError("Une reprise est en attente. Termine le compte local avant une nouvelle modification.")
    ip,port,pin,user,password,settings=recovery_settings(data)
    room=data.get("room");recno=data.get("recno")
    if not isinstance(room,str) or not ROOM.fullmatch(room) or type(recno) is not int or recno<0 or data.get("confirm")!=f"REPRENDRE {room}":
        raise ValueError("Confirmation de la chambre à reprendre requise.")
    previous=[r["room"] for r in settings["rooms"]]
    if data.get("existing_rooms")!=previous:raise ValueError("Liste SIP modifiée, actualisez.")
    if len(previous)>=32 and room not in previous:raise ValueError("Limite de 32 comptes atteinte.")
    if previous and sysinfo()["active"] and not sip_idle():raise ValueError("Appel actif ou état inconnu. Aucune modification.")
    client=RecoveryVto(ip,pin,user,password)
    attempted=False
    try:
        client.initialize();before=client.records();target=recovery_target(before,room,recno)
        secret="".join(secrets.choice(RECOVERY_ALPHABET) for _ in range(16))
        item=recovery_item(target,room,secret)
        desired={"ip":ip,"port":port,"rooms":[{"room":r,**({"password":secret} if r==room else {})} for r in previous]}
        if room not in previous:desired["rooms"].append({"room":room,"password":secret})
        build(CFG.read_text(),desired)
        if previous and sysinfo()["active"] and not sip_idle():raise ValueError("Appel actif ou état inconnu. Aucune modification.")
        pending={"room":room,"ip":ip,"port":port,"recno":recno,"ha1":hashlib.md5(f"{room}:VDP:{secret}".encode(),usedforsecurity=False).hexdigest(),
                 "pin":pin,"user":user,"rooms":previous,"phase":"uncertain"}
        # Save only the SIP password-equivalent before the one-shot remote write.
        # This allows a local-only finish after a connection loss or power cut.
        atomic(RECOVERY_PENDING,json.dumps(pending))
        attempted=True
        client.secure("TalkDevManager.updateMulti",{"UpdateInfo":[item]})
        after=client.records()
        recovery_target(after,room,recno)
        if recovery_signature(before)!=recovery_signature(after):raise RuntimeError("Fiches VTO modifiées au-delà des champs attendus.")
        pending["phase"]="confirmed";atomic(RECOVERY_PENDING,json.dumps(pending))
    except Exception:
        if attempted:raise RuntimeError("Commande envoyée au VTO : résultat non entièrement confirmé. Contrôle Dahua puis termine uniquement le compte local ; aucune réémission automatique.") from None
        raise
    finally:client.close()
    try:return recovery_local(pending)
    except Exception:
        raise RuntimeError("Modification VTO confirmée ; compte SIP local en attente. Utilisez « Finaliser le compte local » ; ne changez pas à nouveau le VTO.") from None

def recovery_finish(data):
    pending=recovery_pending()
    if pending and pending.get("kind")=="batch":
        if data.get("confirm")!="FINALISER GROUPE":raise ValueError("Confirmation de la reprise groupée requise.")
        return recovery_batch_local(pending)
    if not pending or data.get("confirm")!=f"FINALISER {pending['room']}":raise ValueError("Confirmation de la reprise en attente nécessaire.")
    return recovery_local(pending)


def setup_rooms(records):
    # Expose only room numbers validated by the same strict rules as existing
    # Dahua room-management actions. No password, name, or raw record returned.
    numbers=set()
    for r in records:
        room=r.get("VTShortNumber","")
        if not isinstance(room,str) or not ROOM.fullmatch(room):continue
        try:managed_record(records,room)
        except ValueError:continue
        numbers.add(room)
    return sorted(numbers,key=lambda room:(int(room),room))

def setup_vto(data,for_apply=False):
    """Read-only VTO verification. Pinning precedes all authentication."""
    ip,port=setup_target(data)
    current_settings=setup_settings(config(CFG.read_text()))
    if current_settings["rooms"] and (ip,port)!=(current_settings["ip"],current_settings["port"]):
        raise ValueError("Un VTO est déjà configuré : utilisez Logements pour modifier ses paramètres.")
    if for_apply and current_settings["rooms"]:
        raise ValueError("Ce boîtier possède déjà des comptes SIP. L'assistant ne les remplace jamais.")
    if data.get("portier_confirmed") is not True:
        raise ValueError("Confirmez la préparation manuelle du VTO en mode portier.")
    if data.get("pin_confirmed") is not True:
        raise ValueError("Comparez et confirmez l'empreinte HTTPS du VTO avant de continuer.")
    # No trust file is changed by a certificate read or a failed VTO connection.
    pin,user,password=vto_credentials({**data,"ip":ip},ip)
    client=VtoClient(ip,pin,user,password)
    records=client.records()
    return ip,port,pin,user,setup_rooms(records)

def setup_automations_ready(state):
    return bool(state["cloud"]["enabled"] and state["monitor"]["auto"] and state["auto_backup"]["enabled"])

def setup_verify(data):
    ip,port,pin,user,rooms=setup_vto(data)
    # The setup action explicitly includes the three automatic protections.
    if not rooms and not setup_settings(config(CFG.read_text()))["rooms"]:
        raise ValueError("Aucune chambre compatible détectée sur le VTO.")
    trust={"ip":ip,"fingerprint":pin,"username":user}
    cloud=CLOUD.snapshot(ip,trust)
    if not cloud["enabled"] or cloud["username"]!=user or cloud["phase"]!="ready":
        cloud=CLOUD.activate({**data,"ip":ip,"username":user,"confirm":True},ip,trust)
    if not cloud["enabled"]:
        raise ValueError("La surveillance cloud n’a pas pu être activée.")
    if not MONITOR.snapshot()["auto"]:
        MONITOR.set_auto({"auto":True})
    if not MONITOR.snapshot()["auto"]:
        raise ValueError("La réparation automatique n’a pas pu être activée.")
    # Keep physical recovery authorization separate; never replace existing keys.
    if not AUTO_BACKUP.snapshot()["enabled"]:
        AUTO_BACKUP.change({"action":"enable","authorize_mirror":False})
    if not AUTO_BACKUP.snapshot()["enabled"]:
        raise ValueError("La sauvegarde automatique n’a pas pu être activée.")
    # On a blank box the cloud target will become bound when SIP is applied.
    if setup_settings(config(CFG.read_text()))["rooms"]:
        atomic(VTO_TRUST,json.dumps(trust))
    return {"ip":ip,"port":port,"rooms":rooms,"automations_ready":True}

def setup_apply(data):
    ip,port=setup_target(data)
    if data.get("confirm") is not True:
        raise ValueError("Confirmez la création de la première configuration SIP.")
    if setup_settings(config(CFG.read_text()))["rooms"]:
        raise ValueError("Ce boîtier possède déjà des comptes SIP. L'assistant ne les remplace jamais.")
    _,_,rooms=validate({"ip":ip,"port":port,"rooms":data.get("rooms")})
    if any(not secret for _,secret in rooms):
        raise ValueError("Chaque chambre doit avoir son mot de passe SIP.")
    # Recheck the VTO on the server at the time of application, not just an earlier
    # browser preview. No writes or unchecked additions on the VTO.
    _,_,pin,user,available=setup_vto(data,for_apply=True)
    if any(room not in available for room,_ in rooms):
        raise ValueError("Une chambre sélectionnée est absente ou non compatible sur le VTO. Actualisez la liste.")
    desired={"ip":ip,"port":port,"rooms":[{"room":room,"password":secret} for room,secret in rooms]}
    # Only public certificate pin and user are saved, never the VTO password.
    # Save prior verified trust even if SIP starts later; the previous SIP
    # configuration is protected by the existing stop/write/rollback procedure.
    atomic(VTO_TRUST,json.dumps({"ip":ip,"fingerprint":pin,"username":user}))
    result=apply(desired,initial_only=True)
    CONNECTIVITY.wake.set()
    CLOUD.wake.set()
    return result

HTML=r"""<!doctype html>
<html lang="fr"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>InterLink · Administration locale</title>
<style>
:root{color-scheme:light;--bg:#f4f6f7;--ink:#172a2c;--muted:#607475;--teal:#086f65;--line:#dce5e4;--white:#fff}
*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--ink);font:15px/1.5 system-ui,-apple-system,BlinkMacSystemFont,"Segoe UI",sans-serif}button,input{font:inherit}button{cursor:pointer}button:disabled{opacity:.55;cursor:wait}header{background:#102e30;color:white;padding:22px max(24px,calc((100vw - 1060px)/2));display:flex;justify-content:space-between;align-items:center;gap:12px}.brand{display:flex;align-items:center;gap:12px}.mark{display:grid;place-items:center;width:42px;height:42px;border:1px solid #65aba4;border-radius:12px;color:#a1e2d9;font-weight:800;font-size:13px;letter-spacing:1px}.brand strong{font-size:20px;letter-spacing:-.3px}.brand small{display:block;color:#a5c5c2;font-size:12px}.local{color:#c6e4df;font-size:13px}main{max-width:1108px;margin:auto;padding:34px 24px 48px}h1{font-size:30px;letter-spacing:-1px;margin:0 0 5px}h2{font-size:19px;margin:0;letter-spacing:-.3px}p{margin:0;color:var(--muted)}.lead{margin-bottom:24px}.metrics{display:grid;grid-template-columns:repeat(2,1fr);gap:14px;margin-bottom:24px}.metric,.card{background:white;border:1px solid var(--line);border-radius:14px;box-shadow:0 2px 6px #14393606}.metric{padding:18px 20px}.label{font-size:13px;color:var(--muted);font-weight:600}.value{margin-top:5px;font-size:24px;font-weight:750;letter-spacing:-.6px}.ok{color:#087a5a}.bad{color:#aa362b}.dot{display:inline-block;width:9px;height:9px;border-radius:50%;background:currentColor;margin-right:8px;vertical-align:3px}.card{padding:24px;margin-bottom:16px}.heading{display:flex;gap:12px;align-items:center;justify-content:space-between;margin-bottom:18px}.heading p{font-size:13px;margin-top:3px}.fields{display:grid;grid-template-columns:2fr 1fr;gap:16px}.field label{display:block;font-weight:650;font-size:13px;margin-bottom:6px}input{width:100%;border:1px solid #cbd9d8;border-radius:8px;background:#fcfdfd;padding:11px 12px;color:var(--ink);min-width:0}input:focus{outline:2px solid #78bab1;outline-offset:1px}.rows{display:grid;gap:10px}.room{display:grid;grid-template-columns:1fr 1.65fr auto;gap:12px;align-items:start;padding:14px;border:1px solid var(--line);border-radius:10px;background:#f8faf9}.room .field{min-width:0}.room-meta{font-size:12px;color:var(--muted);margin-top:7px;min-height:18px;font-weight:650}.room-meta.online{color:#087a5a}.room-meta.offline{color:#aa362b}.room-meta.unknown{color:#846a34}button{border:1px solid #cbd9d8;border-radius:9px;padding:10px 15px;background:white;color:var(--ink);font-weight:650;transition:background .15s}button:hover{background:#edf5f2}.primary{background:var(--teal);color:white;border-color:var(--teal)}.primary:hover{background:#05584f}.danger{color:#a63e38;background:#fff}.remove{padding:10px 12px;align-self:start;margin-top:25px}.actions{display:flex;gap:10px;flex-wrap:wrap;justify-content:flex-end;align-items:center;margin-top:18px}.notice{padding:12px 14px;border-radius:9px;margin:12px 0;background:#e8f4f0;color:#155e43;font-size:14px;display:none}.notice.error{background:#faeae7;color:#9e332b}.warning{font-size:13px;color:#775a25;background:#fff7e6;padding:12px 14px;border-radius:8px;margin-top:16px}.mini{font-size:12px;color:var(--muted)}.hardware{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:10px}.stat{background:#f8faf9;border:1px solid var(--line);border-radius:9px;padding:13px;min-width:0}.stat strong{display:block;font-size:17px;margin-top:3px;overflow-wrap:anywhere}.subline{font-size:12px;color:var(--muted);overflow-wrap:anywhere}.name-line{display:grid;grid-template-columns:1fr auto;align-items:end;gap:12px;margin-bottom:16px}.file-field{margin-top:14px}.footer{margin-top:18px;display:flex;justify-content:space-between;color:var(--muted);font-size:12px;gap:12px}@media(max-width:640px){.hardware{grid-template-columns:1fr 1fr}.name-line{grid-template-columns:1fr}.hardware .stat:last-child{grid-column:span 2}header{padding:16px}.local{display:none}main{padding:24px 14px}h1{font-size:26px}.card{padding:17px}.metrics{grid-template-columns:1fr 1fr;gap:8px}.metric{padding:13px}.metric:last-child{grid-column:span 2}.value{font-size:20px}.fields{grid-template-columns:1fr}.room{grid-template-columns:1fr 1fr;gap:8px}.room .field:nth-child(2){grid-column:1/-1;grid-row:2}.remove{grid-column:2;grid-row:1;justify-self:end;margin-top:25px}.heading{align-items:flex-start}.actions{justify-content:stretch}.actions button{flex:1}.footer{flex-direction:column}}
.create-grid{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:14px}.wide{grid-column:1/-1}.connection-box{background:#f8faf9;border:1px solid var(--line);border-radius:10px;padding:16px;margin-bottom:18px}.connection-box summary{cursor:pointer;font-weight:650;margin-bottom:12px}.connection-box .mini{margin-top:7px}.fingerprint{font-family:ui-monospace,monospace;font-size:13px}.form-section{font-size:14px;font-weight:700;margin-bottom:12px}.vto-feedback{min-height:0}.notice.warning-status{display:block;color:#775a25;background:#fff7e6}.vto-note{margin-top:10px}@media(max-width:640px){.create-grid{grid-template-columns:1fr}}
[hidden]{display:none!important}.lead{display:flex;justify-content:space-between;align-items:center;gap:15px;margin-bottom:20px}.live-pill{flex-shrink:0;border:1px solid var(--line);border-radius:8px;padding:8px 11px;background:white;font-size:13px;font-weight:650;color:var(--muted)}.live-pill.ok{background:#e8f4f0;border-color:#bddfd3;color:#087a5a}.live-pill.bad{background:#faeae7;border-color:#efd1cb;color:#aa362b}.tabs{display:flex;flex-wrap:wrap;gap:6px;padding:6px;background:white;border:1px solid var(--line);border-radius:12px;margin-bottom:24px;box-shadow:0 2px 6px #14393606}.nav-tab{flex:1 1 auto;border:1px solid transparent;border-radius:8px;padding:13px 10px;color:var(--muted);background:transparent;white-space:nowrap;min-width:0}.nav-tab:hover,.sub-tab:hover{background:#f0f7f5}.nav-tab[aria-selected="true"]{background:var(--teal);color:white;border-color:var(--teal)}.nav-tab:focus-visible,.sub-tab:focus-visible{outline:2px solid #78bab1;outline-offset:2px}.subtabs{display:flex;flex-wrap:wrap;gap:8px;margin-bottom:16px;border-bottom:1px solid var(--line);padding-bottom:10px}.sub-tab{padding:9px 14px;background:white;color:var(--muted);border:1px solid var(--line)}.sub-tab[aria-selected="true"]{background:#e8f4f0;color:var(--teal);border-color:#9fcfc4}.tab-panel{min-width:0}.tab-panel>.card:last-child{margin-bottom:0}.connection-box{margin-bottom:0}.tabs button:disabled,.subtabs button:disabled{cursor:wait}@media(max-width:640px){.lead{align-items:flex-start;flex-direction:column;gap:8px}.live-pill{padding:6px 10px}.tabs{gap:4px;padding:5px;margin-bottom:18px}.nav-tab{flex:1 1 28%;font-size:13px;padding:10px 5px}.subtabs{gap:5px}.sub-tab{flex:1 1 auto;font-size:13px;padding:8px 9px}}
.monitor-history{list-style:none;padding:0;margin:10px 0 0;max-height:300px;overflow:auto}.monitor-history li{display:flex;gap:12px;padding:10px 0;border-bottom:1px solid var(--line);font-size:13px}.monitor-history time{min-width:145px;color:var(--muted);font-variant-numeric:tabular-nums}.monitor-history span{min-width:0;overflow-wrap:anywhere}@media(max-width:640px){.monitor-history li{flex-direction:column;gap:2px}}
.diagnostic-grid{display:grid;grid-template-columns:repeat(5,minmax(0,1fr));gap:12px}@media(max-width:1020px) and (min-width:851px){.diagnostic-grid{grid-template-columns:repeat(3,minmax(0,1fr))}}.diag-value{font-size:17px;overflow-wrap:anywhere}.diag-value.ok{color:#087a59}.diag-value.bad{color:#a73529}.diag-value.warn{color:#8a641c}@media(max-width:850px){.diagnostic-grid{grid-template-columns:repeat(2,minmax(0,1fr))}}@media(max-width:440px){.diagnostic-grid{grid-template-columns:1fr}}
#diag-history-warning:not([hidden]){display:block}.history-toolbar{display:flex;align-items:center;gap:12px;flex-wrap:wrap;margin:12px 0}.history-toolbar select{max-width:100%;border:1px solid var(--line);border-radius:8px;background:var(--white);font:inherit;color:var(--ink);padding:8px 12px}.history-good{color:#087a59}.history-bad{color:#a73529}.history-neutral{color:var(--muted)}
.setup-steps{display:grid;grid-template-columns:repeat(4,minmax(0,1fr));gap:8px;list-style:none;padding:0;margin:0 0 25px}.setup-steps li{border:1px solid var(--line);background:#f4f7f6;color:var(--muted);padding:11px 9px;border-radius:8px;font-size:13px;font-weight:650;text-align:center}.setup-steps li[aria-current="step"]{background:var(--teal);color:white;border-color:var(--teal)}.setup-steps li.done{background:#e8f4f0;color:#087a59;border-color:#bddfd3}.setup-instructions{margin:12px 0;padding:12px 16px;border:1px solid var(--line);background:#f6faf8;border-radius:10px;font-size:14px}.setup-instructions ol{margin:0;padding-left:22px}.setup-instructions li+li{margin-top:7px}.setup-instructions p{margin:0}.setup-check{display:flex;align-items:flex-start;gap:10px;font-size:14px;margin:12px 0;font-weight:500}.setup-check input{width:17px;height:17px;flex-shrink:0;margin:3px 0;accent-color:var(--teal);padding:0}.setup-inline{display:flex;flex-wrap:wrap;gap:8px;align-items:center}.setup-inline input{flex:1;min-width:190px}.setup-inline button{white-space:nowrap}.setup-network{margin:15px 0}.setup-room-list{max-height:360px;overflow:auto;display:grid;gap:8px;margin-top:12px}.setup-room-choice{display:grid;grid-template-columns:minmax(125px,1fr) minmax(140px,2fr);align-items:center;gap:12px;padding:12px;border:1px solid var(--line);border-radius:8px;background:#f8faf9}.setup-room-choice label{margin:0}.setup-room-choice input[type=password]{width:100%;min-width:0}.setup-extra{display:flex;flex-wrap:wrap;gap:8px;margin:14px 0}.setup-extra button{flex:1 1 200px}@media(max-width:600px){.setup-steps{grid-template-columns:repeat(2,minmax(0,1fr))}.setup-room-choice{grid-template-columns:1fr}}
main[data-loading] .tabs,main[data-loading] .tab-panel{display:none!important}dialog{border:1px solid var(--line);border-radius:14px;color:var(--ink);padding:24px;max-width:min(440px,90vw);width:100%}dialog::backdrop{background:#102e3080}</style></head><body>
<header><div class="brand"><div class="mark">SIP</div><div><strong>InterLink</strong><small>Passerelle d'interphonie · <span id="header-version">Version —</span></small></div></div><div class="local" id="connection">● Administration locale sécurisée par SSH</div></header>
<main data-loading="true"><div class="lead"><div><h1 id="page-title">Configuration du boîtier</h1><p id="page-description">État du boîtier et du service SIP.</p></div><div class="live-pill" id="quick-status" role="status">SIP · état en cours</div></div>
<nav id="main-tabs" class="tabs" role="tablist" aria-label="Rubriques InterLink"><button type="button" class="nav-tab" role="tab" id="tab-accueil" aria-controls="panel-accueil" aria-selected="true" tabindex="0" data-tab="accueil">Accueil</button><button type="button" class="nav-tab" role="tab" id="tab-installation" hidden aria-controls="panel-installation" aria-selected="false" tabindex="-1" data-tab="installation">Installation</button><button type="button" class="nav-tab" role="tab" id="tab-logements" aria-controls="panel-logements" aria-selected="false" tabindex="-1" data-tab="logements">Logements</button><button type="button" class="nav-tab" role="tab" id="tab-reseau" aria-controls="panel-reseau" aria-selected="false" tabindex="-1" data-tab="reseau">Réseau</button><button type="button" class="nav-tab" role="tab" id="tab-sauvegardes" aria-controls="panel-sauvegardes" aria-selected="false" tabindex="-1" data-tab="sauvegardes">Sauvegardes</button><button type="button" class="nav-tab" role="tab" id="tab-maintenance" aria-controls="panel-maintenance" aria-selected="false" tabindex="-1" data-tab="maintenance">Système</button></nav>
<div id="notice" role="status" class="notice"></div><div id="gate-tools" class="card" hidden><div class="actions"><button id="gate-back" type="button">Revenir à l’assistant</button><button id="setup-cancel" type="button">Annuler l’installation</button></div></div>
<dialog id="vto-login"><h2>Connexion au VTO</h2><p id="vto-login-target"></p><div class="field"><label for="vto-login-password">Mot de passe administrateur Dahua</label><input id="vto-login-password" type="password" maxlength="256" autocomplete="new-password"></div><p id="vto-login-status" role="status"></p><div class="actions"><button id="vto-login-ok" type="button" class="primary">Se connecter</button><button id="vto-login-skip" type="button">Plus tard</button></div></dialog>
<section class="tab-panel" id="panel-accueil" role="tabpanel" aria-labelledby="tab-accueil">
<div class="metrics"><div class="metric"><div class="label">Service SIP</div><div class="value" id="status">…</div><div class="mini" id="boot"></div></div><div class="metric"><div class="label">Logements configurés</div><div class="value" id="count">—</div><div class="mini" id="registered-count">Comptes Linphone</div></div></div>
<section class="card"><div class="heading"><div><h2>Diagnostic de connexion</h2><p id="diag-summary" role="status">Premier contrôle en attente.</p></div><button id="monitor-open" type="button">Surveillance et historique</button></div>
<div class="diagnostic-grid">
<div class="stat"><div class="label">Réseau local</div><strong id="diag-local" class="diag-value">—</strong><div class="subline" id="diag-local-note">Interface et route IPv4</div></div>
<div class="stat"><div class="label">VTO · HTTPS</div><strong id="diag-vto" class="diag-value">—</strong><div class="subline" id="diag-vto-note">Port 443</div></div>
<div class="stat"><div class="label">Internet</div><strong id="diag-internet" class="diag-value">—</strong><div class="subline" id="diag-internet-note">Test HTTPS sortant</div></div>
<div class="stat"><div class="label">Cloud VTO</div><strong id="diag-cloud" class="diag-value">Non activé</strong><div class="subline" id="diag-cloud-note">P2P et PaaS</div></div>
<div class="stat"><div class="label">Inscriptions SIP</div><strong id="diag-sip" class="diag-value">—</strong><div class="subline" id="diag-sip-note">Comptes Linphone</div></div>
</div><p class="mini" id="diag-time">Dernier contrôle réseau : —</p></section>


</section>
<section class="tab-panel" id="panel-installation" role="tabpanel" aria-labelledby="tab-installation" hidden>
<section class="card"><div class="heading"><div><h2>Assistant d'installation</h2><p id="setup-intro">Préparation du boîtier et validation des appels.</p></div><div class="live-pill" id="setup-badge">—</div></div>
<ol id="setup-progress" class="setup-steps" aria-label="Progression de l'installation">
<li id="setup-nav-1">1. Boîtier</li><li id="setup-nav-2">2. Portier VTO</li><li id="setup-nav-3">3. Logements SIP</li><li id="setup-nav-4">4. Validation</li>
</ol>
<div id="setup-step-0"><h3>Comment souhaitez-vous configurer InterLink ?</h3><div class="actions"><button id="setup-new" type="button" class="primary">Nouvelle installation</button><button id="setup-restore-link" type="button">Restaurer une sauvegarde</button></div></div>
<div id="setup-step-1" hidden>
<h3>Identifier le boîtier</h3>
<div class="field"><label for="setup-name">Nom du boîtier</label><input id="setup-name" required maxlength="64" autocomplete="off"></div>
<div class="hardware setup-network"><div class="stat"><div class="label">Adresse du boîtier</div><strong id="setup-net-ip">—</strong></div><div class="stat"><div class="label">Mode IPv4</div><strong id="setup-net-mode">—</strong></div><div class="stat"><div class="label">Passerelle</div><strong id="setup-net-gateway">—</strong></div></div>
<p class="mini" id="setup-network-note">Connectez le VTO et InterLink au même réseau local. Le DHCP suffit pour la première configuration ; l'adresse fixe pourra être réglée après l'enregistrement SIP.</p>
<div class="actions"><button id="setup-choice-back" type="button">Retour</button><button id="setup-next-1" type="button" class="primary">Suivant</button></div>
</div>
<div id="setup-step-2" hidden>
<h3>Préparer le portier Dahua</h3>
<div class="setup-instructions"><ol><li>Dans l'interface Dahua, sélectionnez le mode portier et le serveur SIP local du VTO.</li><li>Créez au moins un logement de type VTH, enregistrement public, avec son numéro et son mot de passe SIP.</li><li>Vérifiez que HTTPS fonctionne sur le VTO et relevez son adresse IPv4.</li></ol></div>
<label class="setup-check"><input id="setup-portier" type="checkbox"> Le VTO est préparé en mode portier et les chambres à associer sont créées.</label>
<div class="setup-instructions">
<button id="setup-discover" type="button">Rechercher les VTO sur le réseau</button>
<p id="setup-discovery-status" class="mini" role="status">Recherche facultative sur le réseau local, sans mot de passe. Vous pouvez aussi saisir l'adresse IP manuellement.</p>
<div id="setup-discovery-list" class="setup-room-list"></div>
</div>
<div class="create-grid">
<div class="field"><label for="setup-vto-ip">IPv4 du VTO</label><input id="setup-vto-ip" required placeholder="192.168.1.108" autocomplete="off"></div>
<div class="field"><label for="setup-vto-port">Port SIP UDP</label><input id="setup-vto-port" required type="number" min="1" max="65535" value="5060"></div>
<details class="wide" id="setup-expert-cert"><summary>Mode expert : certificat HTTPS</summary><div class="field wide"><label for="setup-pin">Empreinte SHA-256 du certificat Dahua</label><div class="setup-inline"><input id="setup-pin" class="fingerprint" maxlength="128" required autocomplete="off" spellcheck="false"><button id="setup-read-pin" type="button">Lire l'empreinte</button></div><p class="mini" id="setup-pin-info">L'empreinte lue n'est pas encore vérifiée. Comparez-la à celle du certificat du VTO dans le navigateur ou à une empreinte déjà vérifiée.</p></div>
<div class="wide"><label class="setup-check"><input id="setup-confirm-pin" type="checkbox"> J'ai comparé et vérifié cette empreinte.</label></div></details>
<div class="field"><label for="setup-vto-user">Identifiant Dahua</label><input id="setup-vto-user" value="admin" required maxlength="64" autocomplete="off"></div>
<div class="field"><label for="setup-vto-pass">Mot de passe Dahua</label><input id="setup-vto-pass" type="password" maxlength="256" required autocomplete="new-password"></div>
</div>
<p class="mini">En cliquant sur Suivant, InterLink configure la surveillance cloud (identifiant dérivé conservé localement), la réparation automatique SIP (redémarrage possible en cas de panne) et la sauvegarde automatique chiffrée. Les chambres Dahua ne sont pas modifiées.</p>
<p id="setup-vto-result" class="mini" role="status">Aucune lecture effectuée.</p>
<div class="actions"><button type="button" id="setup-back-2">Retour</button><button type="button" id="setup-verify" class="primary">Suivant</button></div>
</div>
<div id="setup-step-3" hidden>
<h3 id="setup-rooms-title">Associer les logements au boîtier InterLink</h3>
<p id="setup-rooms-note">Les chambres compatibles détectées sur votre portier.</p>
<div id="setup-room-list" class="setup-room-list"></div>
<div id="setup-sip-question" hidden><h3>Connaissez-vous les mots de passe SIP des chambres ci-dessus ?</h3><div class="actions"><button type="button" class="primary" id="setup-sip-yes">Oui</button><button type="button" id="setup-recovery">Non</button></div></div>
<div class="actions"><button type="button" id="setup-back-3">Retour</button><button type="button" id="setup-apply" class="primary">Suivant</button></div>
</div>
<div id="setup-step-4" hidden>
<h3>Vérifier l'installation</h3>
<div class="hardware setup-network"><div class="stat"><div class="label">Inscriptions SIP</div><strong id="setup-sip-state">—</strong></div><div class="stat"><div class="label">Démarrage automatique</div><strong id="setup-boot-state">—</strong></div><div class="stat"><div class="label">Cloud VTO</div><strong id="setup-cloud-state">—</strong></div></div>
<ul id="setup-live-rooms" class="monitor-history"></ul>
<p id="setup-validation-note" class="mini">Attendez l'enregistrement de tous les comptes SIP.</p>
<p id="setup-automation-status" class="mini" role="status">Vérification des automatismes…</p>
<div class="setup-instructions"><p><strong>Association des chambres dans DMSS VDP</strong></p><ol><li>Dans l'application <strong>DMSS VDP</strong>, enregistrez d'abord le VTO, puis associez chaque numéro de chambre au compte DMSS de l'occupant concerné.</li><li>Sur le téléphone de chaque occupant, vérifiez la réception d'un appel réel dans l'application <strong>DMSS</strong>, la vidéo et l'audio.</li><li>Testez l'ouverture si elle est raccordée.</li></ol></div>
<label class="setup-check"><input id="setup-dmss-tested" type="checkbox"> J'ai associé les chambres aux comptes DMSS dans DMSS VDP et vérifié un appel réel vers chaque logement.</label>
<label class="setup-check"><input id="setup-door-tested" type="checkbox"> J'ai vérifié l'ouverture (ou elle n'est pas raccordée).</label>
<p id="setup-complete-note" class="mini"></p>
<div class="actions"><button type="button" id="setup-back-4">Retour</button><button type="button" id="setup-finish" class="primary">Terminer</button></div>
</div>
<div id="setup-feedback" class="notice" role="status"></div>
</section>
</section>
<section class="tab-panel" id="panel-logements" role="tabpanel" aria-labelledby="tab-logements" hidden>
<div class="subtabs" role="tablist" aria-label="Gestion des logements"><button type="button" role="tab" class="sub-tab" id="tab-sip" aria-controls="sub-sip" aria-selected="true" tabindex="0" data-subtab="sip">Comptes SIP</button><button type="button" role="tab" class="sub-tab" id="tab-recovery" aria-controls="sub-recovery" aria-selected="false" tabindex="-1" data-subtab="recovery">Reprendre des logements</button><button type="button" role="tab" class="sub-tab" id="tab-create" aria-controls="sub-create" aria-selected="false" tabindex="-1" data-subtab="create">Créer un logement</button><button type="button" role="tab" class="sub-tab" id="tab-delete" aria-controls="sub-delete" aria-selected="false" tabindex="-1" data-subtab="delete">Supprimer un logement</button><button type="button" role="tab" class="sub-tab" id="tab-appels" aria-controls="sub-appels" aria-selected="false" tabindex="-1" data-subtab="appels">Appels VTO</button></div>
<div id="sub-sip" role="tabpanel" aria-labelledby="tab-sip">
<form id="settings"><section class="card"><div class="heading"><div><h2>Serveur SIP</h2><p>Paramètres du visiophone en mode portier.</p></div></div><div class="fields"><div class="field"><label for="ip">Adresse IPv4 du VTO</label><input id="ip" required placeholder="192.168.1.108" autocomplete="off"></div><div class="field"><label for="port">Port SIP (UDP)</label><input id="port" type="number" min="1" max="65535" required></div></div></section>
<section class="card"><div class="heading"><div><h2>Logements</h2><p>Comptes Linphone du boîtier. L'ajout ou la suppression dans cette liste ne modifie pas le VTO.</p></div><button type="button" id="add">+ Ajouter SIP seul</button></div><div class="rows" id="rooms"></div><div class="warning">Le statut indique l’enregistrement rapporté par Linphone, pas la réception d’un appel DMSS. Après modification ou coupure, testez un appel. Le statut peut rester ancien jusqu’au prochain renouvellement SIP.</div><div class="actions"><button type="button" id="reload">Actualiser</button><button type="submit" class="primary" id="save">Enregistrer et appliquer</button></div></section></form>
</div>
<section class="card" id="sub-recovery" role="tabpanel" aria-labelledby="tab-recovery" hidden>
<div class="heading"><div><h2>Reprendre des logements existants</h2><p>Sans sauvegarde ni ancien mot de passe SIP. Sélection individuelle ou groupée (VTO6631Q-WP).</p></div></div>
<div class="create-grid">
<div class="field"><label for="rec-ip">IPv4 du VTO</label><input id="rec-ip" required autocomplete="off"></div>
<div class="field"><label for="rec-port">Port SIP UDP</label><input id="rec-port" type="number" min="1" max="65535" value="5060" required></div>
<details class="wide" id="rec-expert-cert"><summary>Mode expert : certificat HTTPS</summary><div class="field wide"><label for="rec-pin">Empreinte SHA-256 du certificat Dahua</label><div class="setup-inline"><input id="rec-pin" required autocomplete="off" spellcheck="false"><button type="button" id="rec-read-pin">Lire l'empreinte</button></div><label class="setup-check"><input type="checkbox" id="rec-pin-confirm"> J'ai comparé et vérifié l'empreinte du portier.</label></div></details>
<div class="field"><label for="rec-user">Identifiant Dahua</label><input id="rec-user" value="admin" required autocomplete="off"></div>
<div class="field" id="rec-pass-field"><label for="rec-pass">Mot de passe Dahua</label><input id="rec-pass" type="password" maxlength="256" required autocomplete="new-password"></div>
</div>
<p id="rec-session-note" class="mini" role="status" hidden>Connexion Dahua authentifiée. Les accès déjà vérifiés sont réutilisés.</p><div class="actions"><button type="button" id="rec-scan">Lire les logements compatibles</button></div>
<div class="field"><div class="heading"><div><label>Logements à reprendre</label><p class="mini" id="rec-count">0 logement(s) sélectionné(s)</p></div><div class="actions"><button type="button" id="rec-select-all" disabled>Tout sélectionner</button><button type="button" id="rec-select-none" disabled>Tout désélectionner</button></div></div><p class="mini" id="rec-list-empty">Lisez les logements compatibles.</p><div id="rec-rooms" role="group" aria-label="Logements à reprendre" style="display:grid;gap:6px;max-height:350px;overflow:auto"></div></div><style>.rec-room{display:flex;align-items:center;gap:12px;padding:12px;background:#f4f7f6;border:1px solid #dfe7e5;border-radius:9px;margin:0!important;cursor:pointer}.rec-room input{width:18px!important;height:18px;flex-shrink:0;accent-color:#086d65}.rec-room .mini{margin-left:auto;font-weight:400}</style>
<p class="warning">InterLink génère un mot de passe SIP distinct pour chaque chambre sélectionnée, puis configure Linphone. Ne sélectionnez aucun logement desservi par un autre boîtier InterLink ou un VTH encore utilisé. Les anciens équipements ne pourront plus s’inscrire. Les appels seront brièvement interrompus. Aucun logement n’est supprimé.</p>
<label class="setup-check"><input id="rec-authorize" type="checkbox"> Intervention autorisée, aucun appel en cours et anciens équipements SIP arrêtés pour les logements sélectionnés.</label>
<div class="actions"><button type="button" class="primary" id="rec-apply" disabled>Reprendre la sélection</button></div>
<div id="rec-pending" class="warning" hidden><strong>Reprise en attente</strong><p id="rec-pending-note"></p><div class="actions"><button id="rec-finish" type="button">Finaliser le compte local</button></div></div>
<div id="rec-feedback" class="notice" role="status"></div>
<p class="mini">Après la reprise, vérifiez les inscriptions SIP et un appel DMSS pour chaque logement. Les mots de passe ne sont jamais affichés. En cas d’interruption, les comptes locaux en attente peuvent être finalisés sans réémettre les écritures VTO.</p>
</section>

<form id="create-both" hidden><section class="card">
<div class="heading"><div><h2>Connexion au VTO</h2><p>Authentification nécessaire pour consulter ou modifier les paramètres du Dahua.</p></div></div>
<div class="connection-box"><div class="form-section">Connexion HTTPS au VTO <span class="mini" id="vto-target"></span></div>
<div class="create-grid">
<div class="field wide"><label for="vto-pin">Empreinte SHA-256 du certificat Dahua</label><input id="vto-pin" class="fingerprint" maxlength="128" required autocomplete="off" spellcheck="false" placeholder="64 caractères hexadécimaux"><p class="mini" id="vto-pin-note">Vérifiez cette empreinte sur le VTO avant de la saisir. Elle sera mémorisée pour cette adresse.</p></div>
<div class="field"><label for="vto-user">Identifiant administrateur Dahua</label><input id="vto-user" value="admin" required maxlength="64" autocomplete="off"></div>
<div class="field"><label for="vto-pass">Mot de passe administrateur Dahua</label><input id="vto-pass" type="password" required maxlength="256" autocomplete="new-password"><p class="mini">Conservé uniquement en mémoire pendant votre session sécurisée.</p></div>
</div><div class="actions"><button id="vto-check" type="button">Vérifier la connexion</button></div></div>
</section>
<section class="card" id="sub-create" role="tabpanel" aria-labelledby="tab-create" hidden><div class="heading"><div><h2>Créer un logement sur le VTO et Linphone</h2><p>Crée la chambre Dahua puis enregistre son compte SIP sur ce boîtier.</p></div></div>
<div class="create-grid">
<div class="field"><label for="new-first">Prénom</label><input id="new-first" autocomplete="off" maxlength="64"></div>
<div class="field"><label for="new-last">Nom</label><input id="new-last" autocomplete="off" maxlength="64"></div>
<div class="field wide"><label for="new-nick">Pseudo</label><input id="new-nick" autocomplete="off" maxlength="64"></div>
<div class="field"><label for="new-room">Numéro de chambre</label><input id="new-room" inputmode="numeric" pattern="[0-9]{1,12}" required maxlength="12" autocomplete="off" placeholder="9905"></div>
<div class="field"><label for="new-password">Mot de passe d'inscription SIP</label><input id="new-password" type="password" minlength="4" maxlength="32" required autocomplete="new-password"></div>
<div class="field"><label>Type d'appareil</label><p>VTH</p></div>
<div class="field"><label>Mode d'enregistrement</label><p>Public</p></div>
</div>
<p class="mini vto-note">Utilisez un mot de passe unique et robuste en installation réelle. L'association du téléphone au logement dans DMSS reste à faire séparément.</p>
<div role="status" id="vto-feedback" class="notice vto-feedback"></div>
<div class="actions"><button type="submit" class="primary" id="create-room">Créer sur le VTO et Linphone</button></div>
</section>
<section class="card" id="sub-delete" role="tabpanel" aria-labelledby="tab-delete" hidden><div class="heading"><div><h2>Supprimer un logement du VTO</h2><p>Vérifiez d'abord la connexion au VTO ci-dessus pour charger les logements compatibles.</p></div></div>
<div class="create-grid">
<div class="field wide"><label for="managed-room">Logement</label><select id="managed-room" style="width:100%;padding:11px 12px;border:1px solid #cbd9d8;border-radius:8px;background:#fcfdfd;font:inherit"><option value="">Vérifier la connexion au VTO</option></select></div>
<div class="field"><label for="edit-first">Prénom</label><input id="edit-first" readonly></div>
<div class="field"><label for="edit-last">Nom</label><input id="edit-last" readonly></div>
<div class="field wide"><label for="edit-nick">Pseudo</label><input id="edit-nick" readonly></div>
</div><p class="warning">Modification automatique suspendue : un défaut d'affichage a été observé sur le Dahua. Modifiez le logement depuis l'interface Dahua et, si besoin, actualisez son mot de passe dans la liste SIP seule. Une suppression peut rendre les appels DMSS ou VTH du logement indisponibles. Un compte SIP local est supprimé uniquement s’il existe.</p>
<div id="manage-feedback" class="notice" role="status"></div><div class="actions"><button type="button" class="danger" id="delete-both">Supprimer le logement</button></div>
</section>
<section class="card" id="sub-appels" role="tabpanel" aria-labelledby="tab-appels" hidden>
<div class="heading"><div><h2>Paramètres d'appel</h2><p>Durée de sonnerie avant décrochage (VTO6631Q-WP).</p></div></div>
<div class="create-grid">
<div class="stat"><div class="label">Durée lue sur le VTO</div><strong id="ring-current">—</strong><div class="subline">En secondes</div></div>
<div class="field"><label for="ring-seconds">Nouvelle durée</label><select id="ring-seconds" style="width:100%;padding:11px 12px;border:1px solid #cbd9d8;border-radius:8px;background:#fcfdfd;font:inherit" disabled><option value="">Choisir après lecture</option><option value="30">30 secondes</option><option value="60">60 secondes</option></select></div>
</div>
<p class="warning">Réglage global du VTO, testé sur le modèle de démonstration. Sur un autre modèle ou firmware, chronomètre un appel DMSS après application. Les deux valeurs proposées sont celles testées. Aucun redémarrage de Linphone.</p>
<div id="ring-feedback" class="notice" role="status"></div>
<div class="actions"><button type="button" id="ring-read">Lire la durée actuelle</button><button type="button" class="primary" id="ring-save" disabled>Enregistrer et vérifier</button></div>
</section></form>

</section>
<section class="tab-panel" id="panel-reseau" role="tabpanel" aria-labelledby="tab-reseau" hidden>
<section class="card"><div class="heading"><div><h2>Diagnostic Internet</h2><p>Contrôle automatique depuis le boîtier, environ toutes les minutes.</p></div><div class="live-pill" id="diag-net-state">En attente</div></div>
<div class="hardware"><div class="stat"><div class="label">Dernier contrôle Internet</div><strong id="diag-net-time">—</strong></div><div class="stat"><div class="label">Contrôle HTTPS réussi</div><strong id="diag-net-endpoint" style="overflow-wrap:anywhere">—</strong></div></div>
<p id="diag-net-detail" role="status">Premier contrôle en attente.</p>
<div class="actions"><button type="button" id="diag-toggle" disabled>Désactiver les tests Internet</button></div><div id="diag-feedback" class="notice" role="status"></div>
<p class="mini">Requêtes HTTPS sans identifiants vers connectivitycheck.gstatic.com, puis www.cloudflare.com si nécessaire. Ces services externes peuvent voir l'adresse IP publique et les heures de requête. Aucun contenu d'appel ou identifiant SIP transmis. Un test non confirmé peut provenir d'un filtrage, du DNS ou de l'horloge du boîtier ; il ne déclenche jamais une réparation SIP. Ce test ne vérifie pas les serveurs DMSS.</p></section>
<section class="card"><div class="heading"><div><h2>Service cloud du VTO</h2><p>États P2P et PaaS déclarés par le portier, contrôle toutes les minutes.</p></div><div class="live-pill" id="cloud-mode">Non activé</div></div>
<div class="hardware"><div class="stat"><div class="label">P2P</div><strong id="cloud-p2p" class="diag-value">Non vérifié</strong></div><div class="stat"><div class="label">PaaS · DMSS</div><strong id="cloud-paas" class="diag-value">Non vérifié</strong></div><div class="stat"><div class="label">Dernière lecture</div><strong id="cloud-last">—</strong></div></div>
<p id="cloud-detail" role="status">Surveillance cloud à activer.</p>
<div class="create-grid">
<div class="field"><label for="cloud-user">Compte Dahua pour le diagnostic</label><input id="cloud-user" required maxlength="64" autocomplete="off"></div>
<div class="field"><label for="cloud-password">Mot de passe Dahua</label><input id="cloud-password" type="password" required maxlength="256" autocomplete="new-password"></div>
</div>
<p class="mini" id="cloud-pin-note">Certificat HTTPS VTO à vérifier dans Logements avant activation.</p>
<p class="warning">L'activation conserve dans le dossier privé du boîtier un dérivé du mot de passe, suffisant pour s'authentifier auprès de ce VTO avec les droits du compte. Préfère un compte Dahua limité si ses droits permettent la lecture. Le mot de passe en clair n'est pas conservé et le secret dérivé n'est pas inclus dans les sauvegardes. La désactivation supprime ce secret local.</p>
<div class="actions"><button type="button" class="danger" id="cloud-disable" disabled>Désactiver et supprimer l'identifiant</button><button type="button" class="primary" id="cloud-enable" disabled>Activer la surveillance cloud</button></div>
<div id="cloud-feedback" class="notice" role="status"></div>
<p class="mini">Un incident cloud ne déclenche jamais un redémarrage SIP. Même lorsque les deux états sont en ligne, la réception DMSS doit être testée par un appel réel.</p></section>
<section class="card"><div class="heading"><div><h2>Réseau du boîtier InterLink</h2><p>Paramètres réellement détectés sur le boîtier.</p></div><button id="copy-network" type="button">Copier les paramètres</button></div>
<div class="hardware">
<div class="stat"><div class="label">Interface vers le VTO</div><strong id="net-interface">—</strong><div class="subline" id="net-backend"></div></div>
<div class="stat"><div class="label">Mode IPv4</div><strong id="net-mode">—</strong></div>
<div class="stat"><div class="label">Adresse IPv4 du boîtier InterLink</div><strong id="net-ip">—</strong><div class="subline" id="net-other"></div></div>
<div class="stat"><div class="label">Masque de sous-réseau</div><strong id="net-mask">—</strong><div class="subline" id="net-prefix"></div></div>
<div class="stat"><div class="label">Passerelle IPv4</div><strong id="net-gateway">—</strong></div>
<div class="stat"><div class="label">Adresse MAC</div><strong id="net-mac">—</strong><div class="subline">Pour une réservation DHCP</div></div>
<div class="stat wide"><div class="label">Résolveurs DNS configurés</div><strong id="net-dns">—</strong></div>
</div>
<div class="warning" id="net-note">Pour une adresse stable, réserve l'adresse IPv4 actuelle dans le serveur DHCP du réseau à l'aide de l'adresse MAC.</div>
<div id="net-feedback" class="notice" role="status"></div>
</section>
<section class="card"><div class="heading"><div><h2>Accès par nom réseau</h2><p>Retrouver le boîtier même si son adresse IPv4 change.</p></div><button id="copy-discovery" type="button" disabled>Copier l'adresse</button></div>
<div class="hardware"><div class="stat wide"><div class="label">Adresse HTTPS par nom</div><strong id="discovery-url">Non activé</strong><div class="subline" id="discovery-details">Activation initiale du certificat par SSH.</div></div></div>
<div class="warning" id="discovery-note">L'accès par nom nécessite la résolution mDNS et un certificat approuvé sur l'ordinateur de maintenance.</div>
</section>
<section class="card"><div class="heading"><div><h2>Configuration IPv4</h2><p>DHCP automatique ou adresse fixe.</p></div></div>
<div id="net-edit-unavailable" class="warning">Module réseau à activer une première fois par SSH.</div>
<form id="net-edit" hidden>
<fieldset id="net-edit-fields" style="border:0;padding:0;margin:0;min-width:0">
<div class="field"><label for="net-edit-mode">Mode d'adressage</label><select id="net-edit-mode" style="width:100%;font:inherit;padding:11px;border:1px solid #cbd9d8;border-radius:8px;background:#fcfdfd"><option value="dhcp">DHCP · automatique</option><option value="static">IP fixe · manuelle</option></select></div>
<div id="net-static-fields" class="create-grid" style="margin-top:14px" hidden>
<div class="field"><label for="net-edit-ip">Adresse IPv4</label><input id="net-edit-ip" maxlength="15" autocomplete="off"></div>
<div class="field"><label for="net-edit-mask">Masque de sous-réseau</label><input id="net-edit-mask" maxlength="15" autocomplete="off" placeholder="255.255.255.0"></div>
<div class="field"><label for="net-edit-gateway">Passerelle IPv4</label><input id="net-edit-gateway" maxlength="15" autocomplete="off"></div>
<div class="field"><label for="net-edit-dns1">DNS IPv4 principal</label><input id="net-edit-dns1" maxlength="15" autocomplete="off"></div>
<div class="field"><label for="net-edit-dns2">DNS IPv4 secondaire (facultatif)</label><input id="net-edit-dns2" maxlength="15" autocomplete="off"></div>
</div>
<p class="warning">Utilisez une IP réservée ou libre, hors plage DHCP attribuable aux autres appareils. La modification peut interrompre les appels. Les réglages IPv6 existants sont conservés ; leurs DNS automatiques peuvent rester présents.</p>
</fieldset>
<div class="field" style="margin-top:16px"><label for="net-edit-password">Mot de passe InterLink</label><input id="net-edit-password" type="password" maxlength="512" autocomplete="current-password"></div>
<div class="notice error" id="net-action-feedback" role="alert" hidden></div>
<div class="notice warning-status" id="net-transaction" role="status" hidden></div>
<div id="net-working" class="connection-box" style="margin-top:12px" role="status" hidden><div class="heading" style="margin-bottom:8px"><div><strong id="net-working-title">Application des paramètres réseau en cours…</strong><p id="net-working-description">Le compte à rebours démarrera après la vérification des nouveaux paramètres.</p></div></div><progress aria-label="Opération réseau en cours" style="width:100%;height:12px;accent-color:var(--teal)"></progress></div>
<div id="net-countdown" class="connection-box" style="margin-top:12px" hidden><div class="heading" style="margin-bottom:8px"><div><strong>Confirmer avant le retour arrière</strong><p>Temps restant pour valider la configuration</p></div><strong id="net-countdown-time" style="font-size:23px;font-variant-numeric:tabular-nums">02:00</strong></div><progress id="net-countdown-bar" max="120" value="120" aria-label="Temps restant avant restauration" style="width:100%;height:12px;accent-color:var(--teal)"></progress></div>
<div class="actions"><button id="net-edit-cancel" type="button" class="danger" hidden>Annuler les réglages</button><button id="net-edit-confirm" type="button" class="primary" hidden>Confirmer les nouveaux réglages</button><button id="net-edit-apply" type="submit" class="primary">Appliquer avec retour arrière</button></div>
<p class="mini">Après application, reconnectez-vous au nom réseau du boîtier et confirmez dans les 120 secondes. Sans confirmation, les réglages précédents sont rétablis automatiquement.</p>
</form></section>

</section>
<section class="tab-panel" id="panel-sauvegardes" role="tabpanel" aria-labelledby="tab-sauvegardes" hidden>
<section class="card" id="backup-auto-card">
<div class="heading"><div><h2>Sauvegarde automatique</h2><p>Deux générations internes, sans phrase secrète de récupération.</p></div><div class="live-pill" id="auto-backup-mode">—</div></div>
<div class="hardware"><div class="stat"><div class="label">Dernière sauvegarde</div><strong id="auto-backup-latest">—</strong><p class="mini" id="auto-backup-latest-detail"></p></div><div class="stat"><div class="label">Précédente</div><strong id="auto-backup-previous">—</strong><p class="mini" id="auto-backup-previous-detail"></p></div><div class="stat"><div class="label">Copie accessible sous Windows</div><strong id="auto-backup-mirror">—</strong><p class="mini" id="auto-backup-mirror-detail"></p></div></div>
<p id="auto-backup-detail" role="status">Attente du premier contrôle.</p>
<div id="auto-backup-enrol">
<label class="checkbox-line"><input id="auto-backup-physical" type="checkbox"> Autoriser la récupération physique de la microSD sans phrase secrète.</label>
<p class="warning">Si vous cochez cette option, une clé propre à ce boîtier sera copiée avec les deux sauvegardes sur la partition FAT de la microSD compatible. Toute personne possédant la carte et cette clé pourra récupérer les identifiants SIP. Conservez la carte à l'abri. Aucun mot de passe administrateur n'est copié.</p>
<div class="actions"><button id="auto-backup-authorize" type="button" hidden>Autoriser la récupération sur carte</button></div>
</div>
<div class="actions"><button id="auto-backup-toggle" class="primary" type="button" disabled>Activer la sauvegarde automatique</button></div>
<h3 style="margin-top:20px">Télécharger une sauvegarde externe</h3>
<p>Pour emporter un fichier hors du boîtier, crée une phrase secrète. Aucun fichier contenant la clé physique n'est téléchargeable ici.</p>
<div class="create-grid">
<div class="field"><label for="auto-backup-pass">Nouvelle phrase secrète de l'export</label><input id="auto-backup-pass" type="password" maxlength="128" minlength="12" autocomplete="new-password" placeholder="12 caractères minimum"></div>
<div class="field"><label for="auto-backup-confirm">Confirmer la phrase de l'export</label><input id="auto-backup-confirm" type="password" maxlength="128" minlength="12" autocomplete="new-password"></div></div>
<div class="actions"><button id="auto-backup-latest-download" type="button" disabled>Télécharger la dernière</button><button id="auto-backup-previous-download" type="button" disabled>Télécharger la précédente</button></div>
<p class="notice" id="auto-backup-feedback" role="status" hidden></p>
<p class="mini">Une nouvelle génération est créée après trois minutes de contrôles SIP réussis, seulement si la configuration a changé. La panne du VTO ne remplace pas les sauvegardes. Une carte endommagée peut perdre les deux fichiers : conservez aussi un export chiffré sur un autre support. Pause : aucune nouvelle copie, mais une clé déjà copiée reste sur la carte. Tester DMSS séparément.</p>
</section>
<section class="card"><div class="heading"><div><h2>Sauvegarde portable</h2><p>Exporter le serveur SIP, les chambres, leurs identifiants SIP et le nom du boîtier dans un fichier chiffré.</p></div></div>
<div class="field"><label for="backup-pass">Phrase secrète de sauvegarde</label><input id="backup-pass" type="password" minlength="12" maxlength="128" autocomplete="new-password" placeholder="12 caractères minimum"></div>
<div class="actions"><button id="export-backup">Télécharger la sauvegarde chiffrée</button></div>
<div class="file-field field"><label for="import-file">Fichier à restaurer</label><input type="file" id="import-file" accept=".json,application/json"></div>
<div class="actions"><button class="danger" id="import-backup">Importer la sauvegarde</button><span id="import-status" role="status" aria-live="polite"></span></div><p class="mini">Conservez la phrase secrète séparément. Le fichier ne contient ni le mot de passe administrateur ni les clés HTTPS. Une importation remplace les chambres SIP de ce boîtier, mais ne modifie pas les chambres sur le VTO.</p></section>

</section>
<section class="tab-panel" id="panel-maintenance" role="tabpanel" aria-labelledby="tab-maintenance" hidden>
<section class="card"><div class="heading"><div><h2>Informations du boîtier</h2><p>Mesures locales de la machine Linux.</p></div></div>
<div class="name-line"><div class="field"><label for="box-name">Nom du boîtier (affichage)</label><input id="box-name" maxlength="64" autocomplete="off"></div><button id="save-name">Enregistrer le nom</button></div>
<div class="hardware"><div class="stat"><div class="label">Mémoire SIP</div><strong id="memory">—</strong><div class="subline" id="memory-peak">Pic : —</div></div><div class="stat"><div class="label">Processeur</div><strong id="hw-cpu">—</strong><div class="subline">Utilisation système</div></div><div class="stat"><div class="label">Mémoire vive</div><strong id="hw-ram">—</strong><div class="subline" id="hw-ram-sub"></div></div><div class="stat"><div class="label">Stockage système</div><strong id="hw-disk">—</strong><div class="subline">Partition racine</div></div><div class="stat"><div class="label">Température</div><strong id="hw-temp">—</strong><div class="subline">Capteur CPU/SoC si disponible</div></div><div class="stat"><div class="label">Durée de fonctionnement</div><strong id="hw-uptime">—</strong><div class="subline" id="hw-hostname"></div></div><div class="stat"><div class="label">Adresses réseau</div><strong id="hw-address">—</strong><div class="subline">Lecture seule</div></div></div></section>
<section class="card"><div class="heading"><div><h2>Surveillance SIP</h2><p>Contrôle autonome toutes les 30 secondes, même sans navigateur.</p></div><div class="live-pill" id="monitor-mode">—</div></div>
<div class="hardware"><div class="stat"><div class="label">Dernier contrôle</div><strong id="monitor-last">—</strong></div><div class="stat"><div class="label">Port HTTPS du VTO</div><strong id="monitor-vto">—</strong></div><div class="stat"><div class="label">Tentatives par incident</div><strong id="monitor-attempts">—</strong></div></div>
<p id="monitor-detail" role="status">Premier contrôle en attente.</p>
<div class="actions"><button type="button" class="primary" id="monitor-toggle" disabled>Activer la réparation automatique</button></div>
<p class="mini">La surveillance seule n'interrompt pas les appels. Si vous activez la réparation, InterLink attend au moins trois minutes de défaut confirmé, hors délai de stabilisation après un changement. Il intervient uniquement si le port HTTPS du VTO est joignable et, avant un redémarrage, si Linphone ne signale aucun appel. Deux tentatives au maximum par incident, espacées d'au moins dix minutes. Une intervention peut interrompre les appels ; désactive la réparation avant un arrêt SIP volontaire.</p>
<div id="monitor-feedback" class="notice" role="status"></div>
<h3 style="margin-top:24px">Historique des incidents SIP</h3>
<p class="mini">80 derniers événements conservés localement, sans mots de passe ni contenu des appels.</p>
<ul id="monitor-history" class="monitor-history"><li>Aucun événement enregistré.</li></ul></section>
<section class="card"><div class="heading"><div><h2>Historique Internet et cloud</h2><p>Changements d'état constatés par InterLink, même navigateur fermé.</p></div><button id="download-diagnostic" type="button" class="primary">Télécharger le rapport (.txt)</button></div>
<div class="history-toolbar"><label for="diag-history-filter">Afficher</label><select id="diag-history-filter"><option value="all">Tous les services</option><option value="internet">Internet InterLink</option><option value="p2p">P2P du VTO</option><option value="paas">PaaS du VTO</option></select><span id="diag-history-count" class="mini">—</span></div>
<p class="notice error" id="diag-history-warning" role="status" hidden>Journal indisponible ou incomplet. Vérifiez le stockage du boîtier. La surveillance SIP reste indépendante.</p>
<ul id="diag-history-list" class="monitor-history"><li>Aucun événement enregistré.</li></ul>
<p class="mini">Les 300 derniers changements sont conservés après redémarrage. Les durées de défaut sont des intervalles entre constats. Une absence de confirmation n'est pas une preuve de coupure Internet.</p>
<p class="mini">Le rapport regroupe les mesures matérielles, le réseau, les comptes SIP (nombre uniquement), les états cloud et les deux historiques. Il inclut les IPv4 techniques, sans mots de passe, clés, numéros de chambres ni contenu des appels.</p>
<div id="diagnostic-download-feedback" role="status" class="notice"></div></section>
<section class="card"><div class="heading"><div><h2>Mise à jour d’InterLink</h2><p>Version installée : <strong id="app-version">—</strong>. Installez une nouvelle version web sans interrompre le service SIP.</p></div></div>
<div class="create-grid">
<div class="field wide"><label for="update-file">Fichier de mise à jour (.py)</label><input id="update-file" type="file" accept=".py,text/x-python"></div>
<details class="wide"><summary>Mode expert : empreinte du fichier (facultative)</summary><div class="field wide"><label for="update-hash">Empreinte SHA-256 indépendante</label><input id="update-hash" class="fingerprint" maxlength="128" autocomplete="off" spellcheck="false" placeholder="64 caractères hexadécimaux"></div></details>
<div class="field wide"><label for="update-password">Mot de passe administrateur InterLink</label><input id="update-password" type="password" maxlength="512" autocomplete="current-password"><p class="mini">Le mot de passe utilisé pour vous connecter à InterLink. Ce n’est pas le mot de passe administrateur du portier Dahua.</p></div>
</div><p class="warning">N’installez que les fichiers d'une source de confiance ; si vous disposez d’une empreinte indépendante, renseignez-la dans le mode expert. Ce module met à jour uniquement l'interface web, pas Debian ni les dépendances système.</p>
<div id="update-feedback" class="notice" role="status"></div><div class="actions"><button id="update-now" class="primary" type="button">Installer la mise à jour</button></div></section>
<section class="card"><div class="heading"><div><h2>Maintenance</h2><p>Le service redémarre automatiquement avec le boîtier.</p></div></div><div class="actions"><button id="setup-relaunch" type="button">Lancer l’installation</button><button id="setup-demo" type="button">Simuler une première connexion</button><button id="restart">Redémarrer le service SIP</button><button id="restore" class="danger">Restaurer la sauvegarde précédente</button><button id="reboot-box" class="danger">Redémarrer InterLink</button><button id="poweroff-box" class="danger">Arrêter InterLink</button><p id="power-feedback" role="status" aria-live="polite"></p></div></section>
</section>
<div class="footer"><span>InterLink</span><form action="/deconnexion" method="post" id="logout-form"><button type="submit">Se déconnecter</button></form><span>Identifiants SIP jamais affichés en clair</span></div></main>
<script>
const DEMO_MODE=false;
const $=id=>document.getElementById(id);if(location.protocol==='https:')$('connection').textContent='● Administration locale · HTTPS';let vtoSession=null,vtoPrompted=false,csrf='',dirty=false,busy=false,loaded=false,nameDirty=false,savedIp='',savedRooms=[],managed=[],updateAvailable=false,netData=null,activeTab='accueil',activeSub='sip',ringSnapshot=null;
const mainTabs=['accueil','installation','logements','reseau','sauvegardes','maintenance'],subTabs=['sip','recovery','create','delete','appels'];
const tabDescriptions={accueil:'État du boîtier et du service SIP.',installation:'Configurer le boîtier InterLink et vérifier la mise en service.',logements:'Gérer les comptes SIP et les logements Dahua.',reseau:'Consulter les paramètres de connexion locale.',sauvegardes:'Exporter ou restaurer la configuration du boîtier.',maintenance:'Informations matérielles, ressources et maintenance.'};
let gateActive=false,gateBranch='',gateInitialized=false;
function gateNavigation(){
 $('gate-tools').hidden=!gateActive;
 $('gate-back').hidden=!gateBranch;
 if(!gateActive)gateBranch='';
 $('main-tabs').hidden=gateActive;
 $('backup-auto-card').hidden=gateActive;
 $('export-backup').hidden=gateActive;
 for(const name of mainTabs)$('tab-'+name).hidden=name==='installation'||gateActive;
 for(const name of subTabs)$('tab-'+name).hidden=gateActive&&name!=='recovery';
}
function selectTabs(main,sub=activeSub,writeHash=true){
 if(main==='systeme')main='maintenance';
 if(main==='installation'&&!gateActive)main='accueil';
 if(gateActive&&main!=='installation'&&!(gateBranch==='restore'&&main==='sauvegardes')&&!(gateBranch==='recovery'&&main==='logements'&&sub==='recovery')){main='installation';sub='sip'}
 if(main==='installation'&&gateActive)gateBranch='';
 gateNavigation();
 if(activeTab==='installation'&&main!=='installation')setupClearSecrets();
 if(activeTab==='logements'&&activeSub==='recovery'&&(main!=='logements'||sub!=='recovery')){$('rec-pass').value='';recClear()}
 activeTab=mainTabs.includes(main)?main:'accueil';activeSub=subTabs.includes(sub)?sub:'sip';
 for(const name of mainTabs){const selected=name===activeTab;const button=$('tab-'+name);button.setAttribute('aria-selected',String(selected));button.tabIndex=selected?0:-1;$('panel-'+name).hidden=!selected;}
 for(const name of subTabs){const selected=name===activeSub;const button=$('tab-'+name);button.setAttribute('aria-selected',String(selected));button.tabIndex=selected?0:-1;$('sub-'+name).hidden=!selected;}
 $('create-both').hidden=activeSub==='sip'||activeSub==='recovery';
 $('vto-check').hidden=activeSub==='appels';
 syncRingControls();
 for(const field of $('sub-create').querySelectorAll('input'))field.disabled=activeSub!=='create';
 $('page-description').textContent=tabDescriptions[activeTab];
 if(writeHash){const target='#'+activeTab+(activeTab==='logements'?'/'+activeSub:'');try{history.replaceState(null,'',target)}catch(e){}}
}
function restoreTab(){const [main,sub]=location.hash.slice(1).split('/');selectTabs(main,sub||'sip',false);}
function keyboardTabs(event,names,choice,activate){
 if(busy||gateActive)return;names=names.filter(name=>name!=='installation');let next=names.indexOf(choice);
 if(event.key==='ArrowRight')next=(next+1)%names.length;
 else if(event.key==='ArrowLeft')next=(next-1+names.length)%names.length;
 else if(event.key==='Home')next=0;
 else if(event.key==='End')next=names.length-1;
 else return;
 event.preventDefault();activate(names[next]);$('tab-'+names[next]).focus();
}
for(const name of mainTabs){const b=$('tab-'+name);b.onclick=()=>{if(!busy)selectTabs(name)};b.onkeydown=e=>keyboardTabs(e,mainTabs,name,n=>selectTabs(n));}
for(const name of subTabs){const b=$('tab-'+name);b.onclick=()=>{if(!busy)selectTabs('logements',name)};b.onkeydown=e=>keyboardTabs(e,subTabs,name,n=>selectTabs('logements',n));}
window.addEventListener('hashchange',()=>{if(!busy)restoreTab()});
restoreTab();
function flash(text,error=false){const n=$('notice');n.textContent=text;n.className='notice'+(error?' error':'');n.style.display='block';}
async function request(path,body){if(DEMO_MODE){const j=await demoRequest(path,body);if(Object.hasOwn(j,'vto_session')){vtoSession=j.vto_session;syncCredentials()}return j}const options=body===undefined?{}:{method:'POST',headers:{'Content-Type':'application/json','X-CSRF-Token':csrf},body:JSON.stringify(body)};const r=await fetch(path,{...options,cache:'no-store'});if(r.status===401){location.reload();throw Error('Session expirée.')}let j;try{j=await r.json()}catch{throw Error('Réponse indisponible. Rechargez la page.')}if(Object.hasOwn(j,'vto_session')){vtoSession=j.vto_session;syncCredentials()}if(!r.ok)throw Error(j.error||'Erreur du serveur');return j}
function row(item={room:'',has_password:false}){const box=document.createElement('div');box.className='room';
const a=document.createElement('div');a.className='field';const al=document.createElement('label');al.textContent='Numéro de chambre';const ai=document.createElement('input');ai.value=item.room;ai.required=true;ai.pattern='[0-9]{1,12}';ai.inputMode='numeric';ai.className='number';ai.setAttribute('aria-label','Numéro de chambre');const meta=document.createElement('div');meta.className='room-meta unknown';meta.setAttribute('aria-live','polite');meta.textContent='État SIP indisponible';a.append(al,ai,meta);
const b=document.createElement('div');b.className='field';const bl=document.createElement('label');bl.textContent='Mot de passe SIP';const bi=document.createElement('input');bi.type='password';bi.autocomplete='new-password';bi.placeholder=item.has_password?'Inchangé si laissé vide':'Mot de passe de la chambre';bi.className='password';bi.setAttribute('aria-label','Mot de passe SIP');b.append(bl,bi);
const c=document.createElement('button');c.type='button';c.className='remove danger';c.textContent='Supprimer';c.onclick=()=>{box.remove();dirty=true};box.append(a,b,c);$('rooms').append(box)}
function showStates(d){
const states=new Map(d.rooms.map(r=>[r.room,r.registered]));
const yes=d.rooms.filter(r=>r.registered===true).length;
const known=d.rooms.filter(r=>r.registered===true||r.registered===false).length;
$('registered-count').textContent=known===0?'État SIP indisponible':yes+' / '+d.rooms.length+' enregistrés SIP'+(known<d.rooms.length?' · partiel':'');
for(const el of document.querySelectorAll('.room')){
 const n=el.querySelector('.number').value,meta=el.querySelector('.room-meta'),v=states.get(n);
 meta.className='room-meta '+(v===true?'online':v===false?'offline':'unknown');
 meta.textContent=!states.has(n)?'○ À appliquer':v===true?'● Enregistré SIP':v===false?'● Non enregistré':'○ État SIP indisponible';
}}
function hardwareInfo(h){
if(!h)return;
$('page-title').textContent=h.name||'Configuration du boîtier';
if(!nameDirty&&document.activeElement!==$('box-name'))$('box-name').value=h.name||'';
$('hw-cpu').textContent=h.cpu_pct===null?'—':h.cpu_pct+' %';
$('hw-ram').textContent=h.ram_used==null?'—':h.ram_used+' / '+h.ram_total+' Mio';
$('hw-ram-sub').textContent='Utilisée / totale';
$('hw-disk').textContent=h.disk_used==null?'—':h.disk_used+' / '+h.disk_total+' Gio';
$('hw-temp').textContent=h.temperature==null?'Indisponible':h.temperature+' °C';
const t=h.uptime;
$('hw-uptime').textContent=t==null?'—':Math.floor(t/86400)+' j '+Math.floor((t%86400)/3600)+' h '+Math.floor((t%3600)/60)+' min';
$('hw-hostname').textContent=h.hostname;
$('hw-address').textContent=h.addresses.length?h.addresses.join(' · '):'Indisponible';
}
function networkInfo(n){
 netData=n||null;if(!n)return;
 $('net-interface').textContent=n.interface||'—';$('net-backend').textContent=n.backend||'Non détecté';
 $('net-mode').textContent=n.mode||'Non déterminé';$('net-ip').textContent=n.ip||'—';
 $('net-other').textContent=(n.addresses||[]).filter(a=>!a.startsWith(n.ip+'/')).join(' · ');
 $('net-mask').textContent=n.mask||'—';$('net-prefix').textContent=n.prefix==null?'':'Préfixe /'+n.prefix;
 $('net-gateway').textContent=n.gateway||'—';$('net-mac').textContent=n.mac||'—';
 $('net-dns').textContent=(n.dns||[]).join(' · ')||'—';
 $('net-note').textContent=n.discovery?'L’accès par nom suit l’adresse IPv4 de l’interface de maintenance. Une réservation DHCP reste utile, notamment pour le dépannage.':n.lan_matches===false?'Attention : l’adresse d’écoute HTTPS configurée ('+n.lan+') ne correspond pas à cette interface. Vérifiez la configuration avant de changer une adresse.':'Pour une adresse stable, réserve l’adresse IPv4 actuelle dans le serveur DHCP du réseau à l’aide de l’adresse MAC.';
 $('discovery-url').textContent=n.discovery?.url||'Non activé';
 $('discovery-details').textContent=n.discovery?(n.discovery.device+' · '+(n.discovery.address||'En attente d’une adresse IPv4 privée')):'Activation initiale du certificat par SSH.';
 $('copy-discovery').disabled=!n.discovery?.url||busy;
 $('copy-network').disabled=!n.ip||busy;
 networkEditor(n.control,n);
}
$('copy-discovery').onclick=async()=>{if(!netData?.discovery?.url||busy)return;try{await navigator.clipboard.writeText(netData.discovery.url);flash('Adresse de maintenance copiée.')}catch(e){flash('Presse-papiers indisponible : copiez l’adresse affichée.',true)}};
$('copy-network').onclick=async()=>{if(!netData||busy)return;const n=netData;const value=['InterLink — paramètres réseau','Interface : '+(n.interface||'—'),'Mode : '+n.mode,'IPv4 : '+(n.ip||'—'),'Masque : '+(n.mask||'—'),'Passerelle : '+(n.gateway||'—'),'DNS : '+(n.dns||[]).join(', '),'MAC : '+(n.mac||'—'),'Accès HTTPS par nom : '+(n.discovery?.url||'Non activé'),'VTO : '+savedIp].join('\n');const el=$('net-feedback');try{await navigator.clipboard.writeText(value);el.textContent='Paramètres réseau copiés.';el.className='notice';}catch(e){el.textContent='Presse-papiers indisponible : sélectionnez les valeurs affichées manuellement.';el.className='notice error';}el.style.display='block';};
let netControl=null, netEdited=false, netSending=false, netDeadline=null, netAction=null;
function netActionFeedback(message=''){const el=$('net-action-feedback');el.textContent=message;el.hidden=!message;el.style.display=message?'block':'none'}
function netWorking(){
 const c=netControl, working=netSending||!!c?.action_running||['queued','applying','rollingback'].includes(c?.status);
 $('net-working').hidden=!working;
 if(working){
  const rollback=c?.status==='rollingback'||netAction==='cancel';
  const confirming=!rollback&&netAction==='confirm'&&c?.status!=='applying';
  $('net-working-title').textContent=rollback?'Restauration des paramètres réseau en cours…':confirming?'Enregistrement de la confirmation…':'Application des paramètres réseau en cours…';
  $('net-working-description').textContent=rollback?'Patiente pendant la reconnexion avec les réglages précédents.':confirming?'Patiente pendant la validation définitive.':'Le compte à rebours démarrera après la vérification des nouveaux paramètres.';
  $('net-transaction').hidden=true;
 }else if(c?.available){
  $('net-transaction').hidden=false;
  netAction=null;
 }
}
function netCountdown(){
 const box=$('net-countdown');
 if(netSending||netControl?.action_running||netDeadline===null||netControl?.status!=='awaiting'){box.hidden=true;return}
 const remaining=Math.max(0,Math.ceil((netDeadline-performance.now())/1000));
 box.hidden=false;$('net-countdown-time').textContent=String(Math.floor(remaining/60)).padStart(2,'0')+':'+String(remaining%60).padStart(2,'0');
 $('net-countdown-bar').value=Math.min(120,remaining);
 if(remaining===0)$('net-edit-confirm').disabled=true;
}
setInterval(netCountdown,1000);
function netFields(){const fixed=$('net-edit-mode').value==='static';$('net-static-fields').hidden=!fixed;for(const id of ['net-edit-ip','net-edit-mask','net-edit-gateway','net-edit-dns1'])$(id).required=fixed;}
$('net-edit-mode').onchange=()=>{netEdited=true;netFields()};
$('net-edit-fields').addEventListener('input',()=>{netEdited=true});
function networkEditor(c,n){
 if(!c)return;const previous=netControl?.status;netControl=c;
 if(previous!==c.status&&['queued','applying','awaiting','confirmed','rollingback','rollback','ready','refused'].includes(c.status))netActionFeedback();
 const enabled=!!c.available, byName=!!n?.discovery?.url&&location.origin===n.discovery.url;
 $('net-edit').hidden=!enabled;$('net-edit-unavailable').hidden=enabled;
 if(!enabled){$('net-working').hidden=true;return}
 if(!netEdited&&n&&!c.pending){
  $('net-edit-mode').value=c.configured?.mode==='static'?'static':'dhcp';
  $('net-edit-ip').value=n.ip||'';$('net-edit-mask').value=n.mask||'255.255.255.0';$('net-edit-gateway').value=n.gateway||'';
  const dns=(c.configured?.dns||n.dns||[]).filter(x=>/^\d+\.\d+\.\d+\.\d+$/.test(x));
  $('net-edit-dns1').value=dns[0]||'';$('net-edit-dns2').value=dns[1]||'';netFields();
 }
 const pending=!!c.pending||['queued','applying','awaiting','rollingback'].includes(c.status);
 $('net-edit-fields').disabled=pending||!byName||netSending;
 $('net-edit-apply').hidden=pending;$('net-edit-apply').disabled=!byName||netSending||busy;
 $('net-edit-confirm').hidden=c.status!=='awaiting';$('net-edit-confirm').disabled=!byName||netSending||busy||c.action_running||c.remaining<=0;
 $('net-edit-cancel').hidden=c.status!=='awaiting';$('net-edit-cancel').disabled=netSending||busy||!!c.action_running;
 const box=$('net-transaction');box.hidden=false;
 if(c.status==='awaiting'&&c.remaining!=null){netDeadline=performance.now()+Math.max(0,c.remaining)*1000}
 else{netDeadline=null}
 box.textContent=(!byName?'Pour modifier le réseau, ouvre '+(n?.discovery?.url||'le nom HTTPS du boîtier')+'. ':'')+(c.message||'')+(c.address?' IPv4 : '+c.address+'.':'');
 box.className='notice'+(c.status==='refused'?' error':pending||!byName?' warning-status':'');box.style.display='block';netWorking();netCountdown();
}
async function pollNetwork(){
 if(!netData||!netControl?.available||netSending||activeTab!=='reseau')return;
 try{const r=await request('/api/network/state');csrf=r.csrf||csrf;const old=netControl?.status;networkEditor(r.control,netData);if(old!==r.control.status&&['confirmed','rollback','refused','ready'].includes(r.control.status)){netEdited=false;load()}}
 catch(e){if(netControl?.pending||['queued','applying','awaiting','rollingback'].includes(netControl?.status)){
  $('net-working').hidden=false;$('net-working-title').textContent='Reconnexion au boîtier InterLink en cours…';$('net-working-description').textContent='Si nécessaire, recharge '+(netData?.discovery?.url||'le nom du boîtier')+'. Sans confirmation, retour arrière automatique.';$('net-transaction').hidden=true;
 }}
}
setInterval(pollNetwork,3000);
async function sendNetwork(action){
 if(busy||netSending||!netControl?.available)return;
 if(dirty){netActionFeedback('Enregistrez ou annulez d’abord vos modifications SIP.');return}
 const password=$('net-edit-password').value;if(!password){$('net-edit-password').focus();netActionFeedback('Renseignez votre mot de passe InterLink.');return}
 const data={action,admin_password:password};
 if(action==='apply'){
  data.mode=$('net-edit-mode').value;
  if(data.mode==='static'){for(const k of ['ip','mask','gateway'])data[k]=$('net-edit-'+k).value.trim();data.dns=[$('net-edit-dns1').value.trim(),$('net-edit-dns2').value.trim()].filter(Boolean);}
  if(!confirm('Appliquer les paramètres réseau ? Les appels peuvent être momentanément interrompus. Confirmez par le nom HTTPS dans les 120 secondes après application.'))return;
 }else{data.id=netControl.id;if(action==='cancel'&&!confirm('Rétablir les réglages précédents ?'))return;}
 netActionFeedback();netSending=true;netAction=action;$('net-edit-password').value='';$('net-edit-fields').disabled=true;$('net-edit-apply').disabled=true;$('net-edit-confirm').disabled=true;$('net-edit-cancel').disabled=true;netWorking();netCountdown();
 try{await request('/api/network',data);networkEditor({...netControl,pending:true,status:'queued',message:'Demande envoyée. Attendez la reconnexion.'},netData)}
 catch(e){if(/Failed to fetch|NetworkError|Réponse indisponible|Load failed/i.test(e.message)){networkEditor({...netControl,pending:true,status:'queued',message:'Connexion interrompue ; vérification en cours.'},netData)}else{netActionFeedback(e.message)}}
 finally{netSending=false;networkEditor(netControl,netData);pollNetwork()}
}
$('net-edit').onsubmit=e=>{e.preventDefault();sendNetwork('apply')};
$('net-edit-confirm').onclick=()=>sendNetwork('confirm');
$('net-edit-cancel').onclick=()=>sendNetwork('cancel');
function metrics(d){$('status').textContent=d.service.active?'● Actif':'● Arrêté';$('status').className='value '+(d.service.active?'ok':'bad');$('boot').textContent=d.service.enabled?'Démarrage automatique activé':'Démarrage automatique désactivé';$('count').textContent=d.rooms.length;$('memory').textContent=d.service.memory!==null?d.service.memory+' Mio':'—';$('memory-peak').textContent='Pic : '+(d.service.memory_peak==null?'indisponible':d.service.memory_peak+' Mio');$('restore').disabled=!d.backup||busy;const quick=$('quick-status'),registered=d.rooms.filter(r=>r.registered===true).length,known=d.rooms.filter(r=>r.registered===true||r.registered===false).length;const stateText=d.setup_required?'Installation SIP requise':!d.service.active?'SIP arrêté':known===0?'SIP actif · inscriptions à vérifier':'SIP actif · '+registered+'/'+d.rooms.length+' enregistrés'+(known<d.rooms.length?' (partiel)':'');if(quick.textContent!==stateText)quick.textContent=stateText;quick.className='live-pill '+(d.setup_required?'':d.service.active?'ok':'bad');showStates(d);hardwareInfo(d.hardware);networkInfo(d.network);monitorInfo(d.monitor);autoBackupInfo(d.auto_backup);diagnosticInfo(d.connectivity,d);historyInfo(d.diagnostic_history);setupInfo(d);recInfo(d);$('app-version').textContent=d.version||'—';$('header-version').textContent='Version '+(d.version||'—');updateAvailable=!!d.update?.available;if(d.update?.message&&!busy)updateFeedback(d.update.message,['failed','rollback','refused','unavailable'].includes(d.update.status));$('update-now').disabled=busy||!updateAvailable||d.update?.status==='running';syncRingControls();}
function render(d){csrf=d.csrf||csrf;metrics(d);$('ip').value=d.ip;$('port').value=d.port;$('rooms').replaceChildren();d.rooms.forEach(row);dirty=false;loaded=true;const changed=savedIp!==d.ip||JSON.stringify(savedRooms)!==JSON.stringify(d.rooms.map(r=>r.room));savedIp=d.ip;savedRooms=d.rooms.map(r=>r.room);$('vto-target').textContent='· '+d.ip+':443';$('vto-pin').value=d.vto?.fingerprint||'';$('vto-user').value=d.vto?.username||'admin';$('vto-pin-note').textContent=d.vto?.fingerprint?'Empreinte mémorisée pour ce VTO. Ne la changez qu’après vérification du nouveau certificat.':'Vérifiez cette empreinte sur le VTO avant de la saisir. Elle sera mémorisée pour cette adresse.';if(d.managed_rooms)showManaged(d.managed_rooms);else if(changed)showManaged([]);if(ringSnapshot&&!ringMatches())clearRing();syncRingControls();showStates(d);syncCredentials();}
let stateLoading=false;
async function load(force=false){if(stateLoading)return;stateLoading=true;try{const d=await request('/api/state');csrf=d.csrf||csrf;if(!loaded||force)render(d);else metrics(d);document.querySelector('main').removeAttribute('data-loading');syncCredentials();
 if(!DEMO_MODE&&!vtoPrompted&&d.ip&&d.vto?.fingerprint&&!gateActive&&location.protocol==='https:'){vtoPrompted=true;if(!cachedVto(d.ip,d.vto.fingerprint,d.vto.username)){$('vto-login-target').textContent=d.ip+' · '+d.vto.username;$('vto-login').showModal()}}}catch(e){if(activeTab==='reseau'&&(netControl?.pending||['queued','applying','awaiting','rollingback'].includes(netControl?.status)))return;flash(e.message,true)}finally{stateLoading=false}}
async function action(path,data,message){if(busy)return;if(dirty&&path!=='/api/apply'){selectTabs('logements','sip');flash('Enregistrez ou annulez d’abord vos modifications SIP non appliquées.',true);return;}busy=true;document.querySelectorAll('button').forEach(x=>x.disabled=true);try{const d=await request(path,data);render(d);flash(message)}catch(e){flash(e.message,true)}finally{busy=false;document.querySelectorAll('button').forEach(x=>x.disabled=false);load()}}
$('settings').addEventListener('input',e=>{dirty=true;if(e.target.classList.contains('number')){const meta=e.target.closest('.room').querySelector('.room-meta');meta.className='room-meta unknown';meta.textContent='○ À vérifier après application'}});$('add').onclick=()=>{if($('rooms').children.length>=32)return;row();dirty=true};
$('reload').onclick=()=>{if(!dirty||confirm('Abandonner les modifications non enregistrées ?'))load(true)};
$('settings').onsubmit=e=>{e.preventDefault();const rooms=Array.from(document.querySelectorAll('.room')).map(r=>({room:r.querySelector('.number').value,password:r.querySelector('.password').value}));if(confirm('Appliquer les modifications ? Les appels seront brièvement interrompus.'))action('/api/apply',{ip:$('ip').value,port:$('port').value,rooms},'Configuration appliquée. Vérifiez les chambres sur le VTO.')};
function vtoFeedback(text,kind=''){for(const id of ['vto-feedback','manage-feedback']){const n=$(id);n.textContent=text;n.className='notice vto-feedback'+(kind?' '+kind:'');n.style.display='block';}}
function normalizedPin(value){return String(value||'').replace(/[\s:]/g,'').toUpperCase()}
function cachedVto(ip,pin,user){return !!vtoSession&&vtoSession.ip===ip&&vtoSession.fingerprint===normalizedPin(pin)&&vtoSession.username===user}
function syncCredentials(){
 const groups=[['vto-pass',savedIp,'vto-pin','vto-user'],['setup-vto-pass',$('setup-vto-ip').value,'setup-pin','setup-vto-user'],['rec-pass',$('rec-ip').value,'rec-pin','rec-user'],['cloud-password',savedIp,'vto-pin','cloud-user']];
 for(const [id,ip,pin,user] of groups){const el=$(id),cached=cachedVto(ip,$(pin).value,$(user).value);el.required=!cached;el.placeholder=cached?'Session VTO authentifiée':'Mot de passe Dahua';}
 const recCached=cachedVto($('rec-ip').value.trim(),$('rec-pin').value,$('rec-user').value);
 $('rec-pass-field').hidden=recCached;$('rec-session-note').hidden=!recCached;
 if(recCached)$('rec-pass').value='';

}
function requireVtoPassword(ip,pin,user,id){const input=$(id);if(!input.value&&!cachedVto(ip,pin,user)){input.required=true;input.reportValidity();throw Error('Saisissez le mot de passe administrateur Dahua.')}return input.value}
function vtoData(){if(!loaded)throw Error('Attendez le chargement de la configuration.');if(dirty)throw Error('Enregistrez ou annulez d’abord les modifications SIP non appliquées.');for(const id of ['vto-pin','vto-user'])if(!$(id).reportValidity())throw Error('Renseignez tous les paramètres de connexion Dahua.');return {ip:savedIp,fingerprint:$('vto-pin').value,username:$('vto-user').value,admin_password:requireVtoPassword(savedIp,$('vto-pin').value,$('vto-user').value,'vto-pass')}}
async function vtoAction(path,data,creating){busy=true;
 document.querySelectorAll('button').forEach(x=>x.disabled=true);
 vtoFeedback(creating?'Création sur le VTO, puis enregistrement SIP en cours…':'Opération VTO en cours…');
 try{const d=await request(path,data);render(d);vtoFeedback(d.vto_message,d.vto_warning?'warning-status':'');if(creating)for(const id of ['new-first','new-last','new-nick','new-room','new-password'])$(id).value='';}
 catch(e){vtoFeedback(e.message+(creating?' Vérifiez les listes avant toute nouvelle tentative.':''),'error');}
 finally{$('vto-pass').value='';busy=false;document.querySelectorAll('button').forEach(x=>x.disabled=false);load();}
}
function ringFeedback(message,error=false){
 const el=$('ring-feedback');el.textContent=message;el.className='notice'+(error?' error':'');el.style.display='block';
}
function ringMatches(){
 return !!ringSnapshot&&ringSnapshot.ip===savedIp&&ringSnapshot.pin===$('vto-pin').value.replace(/[\s:]/g,'').toUpperCase()&&ringSnapshot.user===$('vto-user').value;
}
function syncRingControls(){
 const valid=ringMatches(),value=Number($('ring-seconds').value);
 $('ring-seconds').disabled=busy||!valid;
 $('ring-save').disabled=busy||!valid||![30,60].includes(value)||value===ringSnapshot?.seconds;
 $('ring-read').disabled=busy;
}
function clearRing(){
 ringSnapshot=null;$('ring-current').textContent='—';$('ring-seconds').value='';
 $('ring-feedback').style.display='none';syncRingControls();
}
for(const id of ['vto-pin','vto-user'])$(id).addEventListener('input',()=>{if(ringSnapshot&&!ringMatches())clearRing()});
$('ring-seconds').onchange=syncRingControls;
async function ringAction(write){
 if(busy||activeTab!=='logements'||activeSub!=='appels')return;
 let data;
 try{
  data=vtoData();
  if(write){
   if(!ringMatches())throw Error('Lis d’abord la durée actuelle.');
   const seconds=Number($('ring-seconds').value);
   if(![30,60].includes(seconds)||seconds===ringSnapshot.seconds)throw Error('Choisissez une nouvelle durée de 30 ou 60 secondes.');
   if(!confirm('Passer la durée globale de sonnerie du VTO de '+ringSnapshot.seconds+' à '+seconds+' secondes ?'))return;
   data.seconds=seconds;data.expected_seconds=ringSnapshot.seconds;
  }
 }catch(e){ringFeedback(e.message,true);return;}
 busy=true;document.querySelectorAll('button').forEach(x=>x.disabled=true);
 for(const id of ['vto-pin','vto-user','vto-pass','ring-seconds'])$(id).disabled=true;
 ringFeedback(write?'Application et relecture sur le VTO…':'Lecture de la durée du VTO…');
 try{
  const d=await request(write?'/api/vto/ring/set':'/api/vto/ring/read',data);
  csrf=d.csrf||csrf;
  $('vto-pin').value=d.vto.fingerprint;$('vto-user').value=d.vto.username;
  $('vto-pin-note').textContent='Empreinte mémorisée pour ce VTO.';
  ringSnapshot={ip:data.ip,pin:d.vto.fingerprint,user:d.vto.username,seconds:d.ring_seconds};
  $('ring-current').textContent=d.ring_seconds+' s';
  $('ring-seconds').value=[30,60].includes(d.ring_seconds)?String(d.ring_seconds):'';
  ringFeedback(d.message);
 }catch(e){clearRing();ringFeedback(e.message,true);}
 finally{
  $('vto-pass').value='';
  for(const id of ['vto-pin','vto-user','vto-pass'])$(id).disabled=false;
  busy=false;document.querySelectorAll('button').forEach(x=>x.disabled=false);syncRingControls();load();
 }
}
$('ring-read').onclick=()=>ringAction(false);
$('ring-save').onclick=()=>ringAction(true);
$('vto-check').onclick=()=>{if(busy)return;try{const d=vtoData();vtoAction('/api/vto/check',d,false)}catch(e){vtoFeedback(e.message,'error')}};
$('create-both').onsubmit=e=>{e.preventDefault();if(busy||activeTab!=='logements'||activeSub!=='create')return;try{
 const data={...vtoData(),existing_rooms:savedRooms,first_name:$('new-first').value,last_name:$('new-last').value,nickname:$('new-nick').value,room:$('new-room').value,sip_password:$('new-password').value};
 if(confirm('Créer la chambre '+data.room+' sur le VTO et Linphone ? Les appels seront brièvement interrompus pendant le redémarrage SIP.'))vtoAction('/api/vto/create',data,true);
 }catch(e){vtoFeedback(e.message,'error')}};
function selectManaged(){const r=managed.find(r=>r.room===$('managed-room').value);$('delete-both').textContent=r?(r.local_sip?'Supprimer du VTO et d’InterLink':'Supprimer du VTO uniquement'):'Supprimer le logement';$('edit-first').value=r?.first_name||'';$('edit-last').value=r?.last_name||'';$('edit-nick').value=r?.nickname||'';}
function showManaged(rows){const selected=$('managed-room').value;managed=rows;$('managed-room').replaceChildren();const blank=document.createElement('option');blank.value='';blank.textContent=rows.length?'Choisir un logement':'Vérifier la connexion au VTO';$('managed-room').append(blank);for(const r of rows){const o=document.createElement('option');o.value=r.room;o.textContent=r.room+(r.nickname?' — '+r.nickname:'')+(r.local_sip?' · InterLink':' · VTO uniquement');$('managed-room').append(o)}if(rows.some(r=>r.room===selected))$('managed-room').value=selected;selectManaged();}
$('managed-room').onchange=selectManaged;
function managedData(){const r=managed.find(r=>r.room===$('managed-room').value);if(!r)throw Error('Vérifiez la connexion et sélectionnez un logement.');return {...vtoData(),existing_rooms:savedRooms,room:r.room,local_sip:r.local_sip,recno:r.recno,original:{first_name:r.first_name,last_name:r.last_name,nickname:r.nickname},first_name:r.first_name,last_name:r.last_name,nickname:r.nickname,sip_password:''}}
$('delete-both').onclick=()=>{if(busy)return;try{const d=managedData();if(d.local_sip&&savedRooms.length<2)throw Error('Le dernier compte SIP ne peut pas être supprimé.');const expected='SUPPRIMER '+d.room;const phrase=prompt('Cette opération supprime la chambre '+d.room+(d.local_sip?' du VTO et de Linphone.':' du VTO uniquement. Un écran VTH ou un compte externe peut être affecté.')+' Son association DMSS peut être perdue. Saisissez '+expected+' pour confirmer.');if(phrase===null){vtoFeedback('Suppression annulée.');return;}if(phrase.trim().toUpperCase()!==expected){vtoFeedback('Suppression annulée : saisissez '+expected+'.','error');return;}d.confirm=expected;vtoAction('/api/vto/remove',d,false)}catch(e){vtoFeedback(e.message,'error')}};
function updateFeedback(text,error=false){const n=$('update-feedback');n.textContent=text;n.className='notice'+(error?' error':'');n.style.display='block'}
$('update-now').onclick=async()=>{if(busy||!updateAvailable)return;try{
 if(dirty)throw Error('Enregistrez ou annulez les modifications SIP avant la mise à jour.');
 const file=$('update-file').files[0],expectedSha=$('update-hash').value.replace(/[\s:]/g,'').toUpperCase(),password=$('update-password').value;
 if(!file||file.size<1||file.size>1048576||!/^.+\.py$/i.test(file.name))throw Error('Sélectionnez un fichier de mise à jour InterLink (1 Mio maximum).');
 if(!password||expectedSha&&!/^[A-F0-9]{64}$/.test(expectedSha))throw Error('Renseignez votre mot de passe administrateur et, si fournie, une empreinte valide.');
 const bytes=new Uint8Array(await file.arrayBuffer());if(!window.crypto?.subtle)throw Error('Ouvrez InterLink en HTTPS pour vérifier le fichier.');const sha=Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',bytes))).map(b=>b.toString(16).padStart(2,'0')).join('').toUpperCase();if(expectedSha&&sha!==expectedSha)throw Error('L’empreinte du fichier ne correspond pas.');
 const version=new TextDecoder().decode(bytes).match(/^APP_VERSION\s*=\s*"([0-9.]+)"\s*$/m)?.[1];if(!version)throw Error('Version InterLink non reconnue.');
 if(!confirm('Installer la version '+version+' ? '+(expectedSha?'Empreinte externe concordante. ':'Fichier non signé : vérifiez sa provenance avant installation. ')+'Seule l’interface web va redémarrer.'))return;
 let binary='';for(let i=0;i<bytes.length;i+=8192)binary+=String.fromCharCode(...bytes.subarray(i,i+8192));
 busy=true;document.querySelectorAll('button').forEach(x=>x.disabled=true);$('update-password').value='';updateFeedback('Mise à jour envoyée. L’interface va redémarrer…');
 try{await request('/api/update',{file:btoa(binary),sha256:sha,admin_password:password})}catch(e){if(!/Failed to fetch|NetworkError|Réponse indisponible|Load failed/i.test(e.message))throw e;}
 for(let i=0;i<40;i++){await new Promise(r=>setTimeout(r,2000));try{const d=await request('/api/state');if(d.version===version&&d.update?.status==='success'){updateFeedback(d.update.message);location.reload();return;}if(i>=1&&['rollback','refused','failed'].includes(d.update?.status)){updateFeedback(d.update.message,true);return;}}catch(e){}}
 updateFeedback('Résultat non confirmé. Actualisez la page puis vérifiez la version et le statut.',true);
 }catch(e){updateFeedback(e.message,true)}finally{busy=false;document.querySelectorAll('button').forEach(x=>x.disabled=false);$('update-password').value='';}};
$('restart').onclick=()=>{if(confirm('Redémarrer le service ? Les appels seront brièvement interrompus.'))action('/api/restart',{},'Service redémarré.')};
$('restore').onclick=()=>{if(confirm('Restaurer la configuration précédente et redémarrer le service ?'))action('/api/restore',{},'Configuration précédente restaurée.')};
$('box-name').oninput=()=>nameDirty=true;
$('save-name').onclick=async()=>{if(busy)return;try{const d=await request('/api/name',{name:$('box-name').value});nameDirty=false;hardwareInfo(d.hardware);flash('Nom du boîtier enregistré.')}catch(e){flash(e.message,true)}};
let autoBackupData=null;
const autoBackupDate=t=>Number.isFinite(t)?new Date(t*1000).toLocaleString('fr-FR'):'—';
function autoBackupInfo(d){
 if(!d)return;autoBackupData=d;
 const mode=$('auto-backup-mode');mode.textContent=!d.valid?'Bloquée':d.enabled?'Activée':d.legacy?'Migration disponible':d.configured?'En pause':'Non activée';mode.className='live-pill '+(!d.valid?'bad':d.enabled?'ok':'');
 for(const [key,entry] of [['latest',d.latest],['previous',d.previous]]){
  $('auto-backup-'+key).textContent=entry?autoBackupDate(entry.created):'—';
  $('auto-backup-'+key+'-detail').textContent=entry?entry.rooms+' logement(s) · génération '+entry.generation:'Aucun fichier';
  $('auto-backup-'+key+'-download').disabled=busy||!d.valid||!entry;
 }
 const mirror=d.mirror||{},synced=mirror.state==='synced'&&mirror.generation===d.latest?.generation;
 $('auto-backup-mirror').textContent=synced?'Copiée':mirror.state==='synced'?'Copie en attente':mirror.state==='error'?'Non confirmée':mirror.state==='disabled'?'Non autorisée':mirror.state==='unavailable'?'Non disponible':'En attente';
 $('auto-backup-mirror-detail').textContent=mirror.message||'—';
 $('auto-backup-detail').textContent=d.message+(d.state==='waiting'&&d.elapsed>0?' · '+d.elapsed+' / '+d.required+' s':'');
 $('auto-backup-enrol').hidden=d.mirror_authorized||!d.valid;
 $('auto-backup-authorize').hidden=!d.configured||d.mirror_authorized;
 $('auto-backup-authorize').disabled=busy||!d.valid;
 $('auto-backup-physical').disabled=busy;
 $('auto-backup-toggle').disabled=busy||!d.valid;$('auto-backup-toggle').textContent=d.enabled?'Mettre en pause':d.legacy?'Migrer les sauvegardes existantes':d.configured?'Réactiver la sauvegarde':'Activer la sauvegarde automatique';
}
function autoBackupFeedback(text,error=false){const n=$('auto-backup-feedback');n.hidden=false;n.textContent=text;n.className='notice'+(error?' error':'');}
$('auto-backup-toggle').onclick=async()=>{
 if(busy||!autoBackupData?.valid)return;
 const data=autoBackupData.enabled?{action:'pause'}:{action:'enable',authorize_mirror:$('auto-backup-physical').checked};
 busy=true;autoBackupInfo(autoBackupData);
 try{const r=await request('/api/auto-backup',data);autoBackupData=r.auto_backup;autoBackupFeedback(data.action==='enable'?'Mode carte activé. Les anciennes générations valides sont préservées.':'Sauvegarde automatique en pause. Les fichiers restent conservés.');}
 catch(e){autoBackupFeedback(e.message,true)}
 finally{busy=false;autoBackupInfo(autoBackupData);load();}
};
$('auto-backup-authorize').onclick=async()=>{
 if(busy||!autoBackupData?.valid||!$('auto-backup-physical').checked){autoBackupFeedback('Cochez l’autorisation de récupération physique.',true);return;}
 busy=true;autoBackupInfo(autoBackupData);
 try{const r=await request('/api/auto-backup',{action:'authorize_mirror',confirm:true});autoBackupData=r.auto_backup;autoBackupFeedback('Récupération physique autorisée. Copie conditionnée au module microSD.');}catch(e){autoBackupFeedback(e.message,true)}
 finally{busy=false;autoBackupInfo(autoBackupData);load();}
};
async function autoBackupDownload(which){
 if(busy||!autoBackupData?.valid||!autoBackupData[which])return;
 const passphrase=$('auto-backup-pass').value,confirmation=$('auto-backup-confirm').value;
 if(passphrase.length<12||passphrase!==confirmation){autoBackupFeedback('Saisissez deux fois la même phrase de 12 caractères minimum pour l’export.',true);return;}
 $('auto-backup-pass').value='';$('auto-backup-confirm').value='';
 busy=true;autoBackupInfo(autoBackupData);
 try{const r=await request('/api/auto-backup/download',{which,passphrase,confirmation});
 const blob=new Blob([JSON.stringify(r.backup_file,null,2)],{type:'application/json'}),url=URL.createObjectURL(blob),a=document.createElement('a');
 a.href=url;a.download='rasip-auto-'+r.backup_file.generation+'.vto.json';document.body.append(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(url),2000);
 autoBackupFeedback('Fichier portable chiffré téléchargé. Conservez sa nouvelle phrase secrète.');
 }catch(e){autoBackupFeedback(e.message,true)}finally{busy=false;autoBackupInfo(autoBackupData);load();}
}
$('auto-backup-latest-download').onclick=()=>autoBackupDownload('latest');
$('auto-backup-previous-download').onclick=()=>autoBackupDownload('previous');
function backupSecret(){const p=$('backup-pass').value;if(p.length<12)throw Error('Choisissez une phrase secrète de 12 caractères minimum.');return p}
$('export-backup').onclick=async()=>{if(busy)return;busy=true;$('export-backup').disabled=true;try{
 const passphrase=backupSecret(),d=await request('/api/export',{passphrase});
 const blob=new Blob([JSON.stringify(d.backup_file,null,2)],{type:'application/json'});
 const url=URL.createObjectURL(blob),a=document.createElement('a');a.href=url;a.download='vto-backup-'+new Date().toISOString().slice(0,10)+'.vto.json';document.body.append(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(url),2000);
 $('backup-pass').value='';flash('Sauvegarde chiffrée téléchargée. Conservez sa phrase secrète.');
 }catch(e){flash(e.message,true)}finally{busy=false;$('export-backup').disabled=false}};
$('import-backup').onclick=async()=>{
 if(busy)return;
 const note=$('import-status');let ok=false;
 const say=(t,error=false)=>{note.textContent=t;note.className=error?'bad':'ok'};
 busy=true;document.querySelectorAll('button').forEach(x=>x.disabled=true);
 try{
  if(dirty)throw Error('Enregistrez ou annulez les modifications SIP non appliquées.');
  const file=$('import-file').files[0];if(!file||file.size>48000)throw Error('Sélectionnez un fichier de sauvegarde InterLink valide.');
  const passphrase=backupSecret(),backup_file=JSON.parse(await file.text());
  if(!confirm('Remplacer les chambres SIP et le nom du boîtier par cette sauvegarde ? Le service sera brièvement interrompu.'))return;
  $('backup-pass').value='';nameDirty=false;say('Restauration en cours, veuillez patienter…');
  const d=await request('/api/import',{backup_file,passphrase});render(d);ok=true;
  say('Sauvegarde restaurée avec succès. Vérifiez les inscriptions SIP et les appels.');
  $('import-file').value='';
 }catch(e){say(e.message,true)}
 finally{busy=false;document.querySelectorAll('button').forEach(x=>x.disabled=false);load()}
};
async function powerAction(operation){
 if(busy||dirty||!confirm((operation==='poweroff'?'Arrêter':'Redémarrer')+' InterLink ? Vérifiez qu’aucun appel n’est en cours.'))return;
 busy=true;document.querySelectorAll('button').forEach(x=>x.disabled=true);const note=$('power-feedback');
 note.textContent='Envoi de la commande…';
 try{
  await request('/api/'+operation,{confirm:operation.toUpperCase()});
  note.textContent=operation==='poweroff'?'Arrêt demandé. Attendez au moins 60 secondes et vérifiez l’arrêt effectif avant de débrancher.':'Redémarrage demandé. Attendez la reconnexion du boîtier.';
 }catch(e){note.textContent='Commande non confirmée : '+e.message+' Vérifiez l’état du boîtier avant de réessayer.'}
 if(operation==='reboot')setTimeout(()=>{busy=false;document.querySelectorAll('button').forEach(x=>x.disabled=false);load(true)},65000);
 else setTimeout(()=>{busy=false;document.querySelectorAll('button').forEach(x=>x.disabled=false)},60000);
}
$('reboot-box').onclick=()=>powerAction('reboot');
$('poweroff-box').onclick=()=>powerAction('poweroff');
let monitorData=null;
function monitorDate(epoch){return Number.isFinite(epoch)?new Date(epoch*1000).toLocaleString('fr-FR'):'—'}
function monitorInfo(m){
 if(!m)return;
 monitorData=m;
 $('monitor-mode').textContent=m.valid?(m.auto?'Réparation active':'Surveillance seule'):'Journal indisponible';
 $('monitor-mode').className='live-pill '+(!m.valid?'bad':m.auto?'ok':'');
 $('monitor-last').textContent=monitorDate(m.last_check);
 $('monitor-vto').textContent=m.reachable===true?'Joignable':m.reachable===false?'Non joignable':'Non vérifié';
 $('monitor-attempts').textContent=m.attempts+' / '+m.max_attempts;
 $('monitor-detail').textContent=m.message;
 const button=$('monitor-toggle');button.disabled=busy||!m.valid;button.textContent=m.auto?'Désactiver la réparation automatique':'Activer la réparation automatique';
 const list=$('monitor-history');list.replaceChildren();
 for(const event of m.events||[]){
  const li=document.createElement('li'),date=document.createElement('time'),description=document.createElement('span');
  date.textContent=monitorDate(event.time);description.textContent=event.message;li.append(date,description);list.append(li);
 }
 if(!list.children.length){const li=document.createElement('li');li.textContent='Aucun événement enregistré.';list.append(li)}
}
$('monitor-open').onclick=()=>{if(!busy){selectTabs('maintenance');$('monitor-toggle').scrollIntoView({block:'center',behavior:'smooth'})}};
$('monitor-toggle').onclick=async()=>{
 if(busy||!monitorData?.valid)return;
 const auto=!monitorData.auto;
 if(auto&&!confirm('Activer la réparation automatique ? Un redémarrage SIP peut brièvement interrompre les appels.'))return;
 busy=true;document.querySelectorAll('button').forEach(b=>b.disabled=true);
 const feedback=$('monitor-feedback');feedback.textContent='Enregistrement du mode…';feedback.className='notice';feedback.style.display='block';
 try{
  const response=await request('/api/monitor',{auto});monitorInfo(response.monitor);
  feedback.textContent=auto?'Réparation activée. Contrôle après stabilisation.':'Réparation désactivée. Surveillance maintenue.';
 }catch(e){feedback.textContent=e.message;feedback.className='notice error'}
 finally{busy=false;document.querySelectorAll('button').forEach(b=>b.disabled=false);if(monitorData)monitorInfo(monitorData);load()}
};

let diagData=null,diagSip=null,diagPending=false;
function diagValue(id,text,tone){const el=$(id);el.textContent=text;el.className='diag-value '+tone}
function diagnosticInfo(c,d){
 if(d){diagSip={active:d.service.active,total:d.rooms.length,known:d.rooms.filter(r=>typeof r.registered==='boolean').length,registered:d.rooms.filter(r=>r.registered===true).length};diagPending=!!d.network?.control?.pending}
 if(d&&d.cloud)cloudInfo(d.cloud,d.ip);
 if(!c||!diagSip)return;
 diagData=c;
 const s=diagSip,l=c.local,i=c.internet,all=s.active&&s.total>0&&s.known===s.total&&s.registered===s.total;
 const localReady=l.local==='ready',vtoReady=l.vto===true,internetReady=i.status==='ok';
 diagValue('diag-local',diagPending?'En transition':localReady?'Route prête':l.local==='down'?'Hors ligne':!l.target?'À configurer':!l.time?'Vérification en cours…':'Non confirmé',diagPending?'warn':localReady?'ok':l.local==='down'?'bad':'warn');
 $('diag-local-note').textContent=l.interface?(l.interface+(l.address?' · '+l.address:'')):'Interface et route IPv4';
 diagValue('diag-vto',diagPending?'En transition':vtoReady?'Joignable':l.vto===false?'Non joignable':!l.target?'À configurer':!l.time?'Vérification en cours…':'Non vérifié',diagPending?'warn':vtoReady?'ok':l.vto===false?'bad':'warn');
 $('diag-vto-note').textContent=(l.target||'VTO')+' :443';
 const internetLabels={ok:'Accessible',limited:'Accès limité',unconfirmed:'Non confirmé',disabled:'Test désactivé',unknown:'En attente'};
 const internetLabel=internetLabels[i.status]||'En attente',internetTone=internetReady?'ok':i.status==='disabled'?'':'warn';
 diagValue('diag-internet',internetLabel,internetTone);
 $('diag-internet-note').textContent=internetReady?'HTTPS sortant vérifié':'Test HTTPS sortant';
 diagValue('diag-sip',s.total===0?'À configurer':!s.active?'Service arrêté':!s.known?'Non vérifié':s.registered+' / '+s.total,all?'ok':s.total===0?'warn':!s.active||s.known===s.total?'bad':'warn');
 $('diag-sip-note').textContent=s.active?(all?'Inscrits':s.known<s.total?'État partiel / inconnu':'Inscriptions à vérifier'):'Linphone inactif';
 let summary='Contrôle en cours. Les appels DMSS doivent être testés séparément.';
 if(diagPending)summary='Modification réseau en cours : attendez la stabilisation.';
 else if(vtoReady&&all&&cloudData?.phase==='ready'&&(cloudData.p2p!=='online'||cloudData.paas!=='online'))summary='SIP local disponible. Au moins un état cloud VTO doit être vérifié.';
 else if(vtoReady&&all&&internetReady&&localReady&&cloudData?.p2p==='online'&&cloudData?.paas==='online')summary='Contrôles réseau, SIP et cloud réussis. Validez DMSS par un appel réel.';
 else if(vtoReady&&all&&internetReady&&localReady)summary='Contrôles réseau et SIP réussis. Vérifiez aussi le cloud du VTO et un appel DMSS.';
 else if(vtoReady&&all&&['unconfirmed','limited'].includes(i.status))summary='VTO et inscriptions SIP disponibles. Internet non confirmé : les appels DMSS à distance peuvent être perturbés.';
 else if(l.vto===false)summary='Port HTTPS du VTO non joignable. Vérifiez son alimentation, son adresse et le réseau local.';
 else if(vtoReady&&!all)summary='Port HTTPS du VTO joignable ; inscriptions SIP à vérifier.';
 else if(vtoReady&&all&&i.status==='disabled')summary='VTO et inscriptions SIP disponibles. Test Internet désactivé.';
 $('diag-summary').textContent=summary;
 $('diag-time').textContent='Dernier contrôle réseau : '+monitorDate(l.time);
 $('diag-net-state').textContent=internetLabel;$('diag-net-state').className='live-pill '+(internetReady?'ok':'');
 $('diag-net-time').textContent=monitorDate(i.time);$('diag-net-endpoint').textContent=i.endpoint||'—';
 $('diag-net-detail').textContent=!c.valid?'Réglage illisible : tests externes bloqués.':internetReady?'Au moins un service HTTPS public a répondu comme attendu.':i.status==='limited'?'Un serveur HTTPS public a répondu, mais pas comme attendu.':i.status==='unconfirmed'?'Aucun test HTTPS public n’a confirmé Internet. Vérifiez Internet, DNS, filtrage et horloge.':i.status==='disabled'?'Tests externes désactivés. Le diagnostic local reste actif.':'Premier contrôle Internet en attente.';
 $('diag-toggle').textContent=c.enabled?'Désactiver les tests Internet':'Activer les tests Internet';
 $('diag-toggle').disabled=busy||!c.valid||diagPending;
}
$('diag-toggle').onclick=async()=>{
 if(busy||!diagData?.valid||diagPending)return;
 const enabled=!diagData.enabled;
 if(enabled&&!confirm('Activer les requêtes de diagnostic HTTPS vers Google et, si nécessaire, Cloudflare ?'))return;
 busy=true;document.querySelectorAll('button').forEach(b=>b.disabled=true);
 const feedback=$('diag-feedback');feedback.textContent='Enregistrement…';feedback.className='notice';feedback.style.display='block';
 try{
  const result=await request('/api/connectivity',{enabled});diagnosticInfo(result.connectivity);
  feedback.textContent=enabled?'Tests Internet activés. Premier résultat en cours.':'Tests Internet désactivés. Surveillance SIP inchangée.';
 }catch(e){feedback.className='notice error';feedback.textContent=e.message}
 finally{busy=false;document.querySelectorAll('button').forEach(b=>b.disabled=false);if(diagData)diagnosticInfo(diagData);load()}
};

let cloudData=null,cloudTarget='',cloudUserEdited=false;
const cloudLabels={online:'En ligne',offline:'Hors ligne',connecting:'Connexion…',disabled:'Désactivé',unknown:'Non vérifié'};
function cloudTone(status){return status==='online'?'ok':status==='offline'?'bad':'warn'}
function cloudInfo(c,target=cloudTarget){
 if(!c)return;
 cloudData=c;cloudTarget=target;
 const both=c.phase==='ready'&&c.p2p==='online'&&c.paas==='online';
 const anyOffline=c.p2p==='offline'||c.paas==='offline'||c.paas==='disabled';
 const headline=!c.configured?'Non activé':both?'En ligne':c.phase==='blocked'?'Suspendu':c.phase==='target_changed'?'À reconfigurer':anyOffline?'À contrôler':c.phase==='ready'?'Partiel':'Non confirmé';
 diagValue('diag-cloud',headline,both?'ok':anyOffline?'bad':c.configured?'warn':'');
 $('diag-cloud-note').textContent=c.configured?'P2P : '+cloudLabels[c.p2p]+' · PaaS : '+cloudLabels[c.paas]:'Diagnostic à activer';
 diagValue('cloud-p2p',cloudLabels[c.p2p]||'Non vérifié',cloudTone(c.p2p));
 diagValue('cloud-paas',cloudLabels[c.paas]||'Non vérifié',cloudTone(c.paas));
 $('cloud-mode').textContent=headline;$('cloud-mode').className='live-pill '+(both?'ok':anyOffline?'bad':'');
 $('cloud-last').textContent=monitorDate(c.last_check);
 $('cloud-detail').textContent=c.message;
 if(!cloudUserEdited&&document.activeElement!==$('cloud-user'))$('cloud-user').value=c.username||vtoSession?.username||'admin';
 $('cloud-pin-note').textContent=c.can_enable?'Certificat VTO mémorisé pour '+target+'. Les requêtes utilisent exclusivement cette empreinte.':'Vérifiez la connexion HTTPS au VTO dans Logements avant d’activer ce diagnostic.';
 $('cloud-enable').textContent=c.configured?'Reconfigurer la surveillance cloud':'Activer la surveillance cloud';
 $('cloud-enable').disabled=busy||!c.can_enable||!c.valid||diagPending;
 $('cloud-disable').disabled=busy||!c.configured;
}
$('cloud-user').oninput=()=>cloudUserEdited=true;
async function cloudAction(activate){
 if(busy||!cloudData)return;
 let data;
 if(activate){
  if(!cloudData.can_enable||!cloudData.valid||diagPending)return;
  if(!$('cloud-user').reportValidity())return;
  try{requireVtoPassword(cloudTarget,$('vto-pin').value,$('cloud-user').value,'cloud-password')}catch(e){if(gateActive)setupFeedback('Authentifiez le VTO à l’étape 2 avant d’activer la surveillance.',true);return}
  if(!confirm('Autoriser InterLink à conserver localement un identifiant dérivé, utilisable auprès de ce VTO même après redémarrage ?'))return;
  data={action:'activate',ip:cloudTarget,username:$('cloud-user').value,admin_password:$('cloud-password').value,confirm:true};
 }else{
  if(!cloudData.configured||!confirm('Désactiver le diagnostic cloud et supprimer son identifiant local ?'))return;
  data={action:'deactivate',confirm:true};
 }
 busy=true;document.querySelectorAll('button').forEach(b=>b.disabled=true);$('cloud-password').value='';
 const feedback=$('cloud-feedback');feedback.textContent=activate?'Authentification et lecture P2P/PaaS…':'Suppression de l’identifiant local…';feedback.className='notice';feedback.style.display='block';
 try{
  const result=await request('/api/cloud',data);cloudUserEdited=false;cloudInfo(result.cloud);if(diagData)diagnosticInfo(diagData);
  feedback.textContent=activate?'Surveillance cloud configurée et première lecture effectuée.':'Surveillance désactivée. Identifiant local supprimé.';
 }catch(e){feedback.className='notice error';feedback.textContent=e.message}
 finally{if(data)delete data.admin_password;busy=false;document.querySelectorAll('button').forEach(b=>b.disabled=false);$('cloud-password').value='';if(cloudData)cloudInfo(cloudData);if(diagData)diagnosticInfo(diagData);load()}
}
$('cloud-enable').onclick=()=>cloudAction(true);
$('cloud-disable').onclick=()=>cloudAction(false);

let historyData=null,reportDownloading=false;
const historyChannels={internet:'Internet InterLink',p2p:'P2P du VTO',paas:'PaaS du VTO'};
const historyLabels={ok:'Accessible',limited:'Accès limité',unconfirmed:'Non confirmé',unknown:'Non vérifié',monitor_off:'Surveillance désactivée',storage_error:'Réglage illisible',online:'En ligne',offline:'Hors ligne',connecting:'Connexion en cours',disabled:'Service désactivé sur le VTO',blocked:'Authentification suspendue',target_changed:'VTO à reconfigurer'};
function historyLabel(channel,status){
 if(status==='unconfirmed'&&channel==='internet')return 'Accès non confirmé';
 if(status==='unconfirmed')return 'Lecture non confirmée';
 if(status==='monitor_off'&&channel==='internet')return 'Test désactivé';
 return historyLabels[status]||'État non reconnu';
}
function historyDuration(seconds){
 const days=Math.floor(seconds/86400),hours=Math.floor((seconds%86400)/3600),minutes=Math.floor((seconds%3600)/60),rest=seconds%60;
 return (days?days+' j ':'')+(hours||days?hours+' h ':'')+(minutes||hours||days?minutes+' min ':'')+rest+' s';
}
function historyInfo(h){
 if(!h)return;
 historyData=h;
 $('diag-history-warning').hidden=h.valid;
 const filter=$('diag-history-filter').value||'all',events=h.events||[];
 const visible=events.filter(e=>filter==='all'||e.channel===filter);
 $('diag-history-count').textContent=visible.length+' / '+events.length+' événements · '+h.limit+' max.';
 const list=$('diag-history-list');list.replaceChildren();
 for(const event of visible){
  const li=document.createElement('li'),date=document.createElement('time'),description=document.createElement('span'),service=document.createElement('strong'),detail=document.createElement('span');
  date.textContent=monitorDate(event.time);
  service.textContent=historyChannels[event.channel]||'Diagnostic';
  detail.textContent=' — '+(event.previous?historyLabel(event.channel,event.previous)+' → ':'Premier constat : ')+historyLabel(event.channel,event.status);
  if(event.status==='ok'||event.status==='online')detail.className='history-good';
  else if(event.status==='offline')detail.className='history-bad';
  else detail.className='history-neutral';
  if(Number.isInteger(event.elapsed)&&event.elapsed>=0)detail.textContent+=' · défaut observé : '+historyDuration(event.elapsed);
  description.append(service,detail);li.append(date,description);list.append(li);
 }
 if(!visible.length){const li=document.createElement('li');li.textContent='Aucun événement pour cette sélection.';list.append(li)}
 $('download-diagnostic').disabled=busy||reportDownloading;
}
$('diag-history-filter').onchange=()=>historyInfo(historyData);
$('download-diagnostic').onclick=async()=>{
 if(busy||reportDownloading)return;
 reportDownloading=true;$('download-diagnostic').disabled=true;
 const feedback=$('diagnostic-download-feedback');feedback.className='notice';feedback.style.display='block';feedback.textContent='Préparation du rapport…';
 try{
  const response=await fetch('/api/diagnostic-report',{cache:'no-store'});
  if(!response.ok||!response.headers.get('Content-Type')?.startsWith('text/plain'))throw Error('Rapport indisponible. Actualisez puis réessaie.');
  const report=await response.blob();
  const url=URL.createObjectURL(report),a=document.createElement('a');
  a.href=url;a.download='interlink-diagnostic-'+new Date().toISOString().slice(0,19).replace(/:/g,'-')+'Z.txt';
  document.body.append(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(url),2000);
  feedback.textContent='Rapport téléchargé. Vérifiez les informations techniques avant de le transmettre.';
 }catch(e){feedback.className='notice error';feedback.textContent=e.message}
 finally{reportDownloading=false;$('download-diagnostic').disabled=busy}
};

let wizardState=null,wizardStep=0,wizardVerified=null,wizardSipKnown=false,wizardRows=[],wizardTopology='',wizardAutoOpened=false;
function setupFeedback(message,error=false){
 const el=$('setup-feedback');el.className='notice'+(error?' error':'');el.style.display=message?'block':'none';el.textContent=message;
}
function setupClearSecrets(){
 $('setup-vto-pass').value='';
 for(const row of wizardRows)if(row.password)row.password.value='';
 wizardVerified=null;wizardSipKnown=false;
 if(wizardState?.setup_required&&wizardStep===3)setWizardStep(2);
}
function setupAutomationsReady(d){return !!(d?.cloud?.enabled&&d?.monitor?.auto&&d?.auto_backup?.enabled)}
function setupReady(){
 const d=wizardState;
 return !!(d&&d.rooms.length&&d.service.active&&d.service.enabled&&d.rooms.every(r=>r.registered===true)&&setupAutomationsReady(d));
}
function setupControls(){
 const d=wizardState,blank=d?.setup_required;
 $('setup-discover').disabled=busy||!d;
 for(const button of $('setup-discovery-list').querySelectorAll('button'))button.disabled=busy||!blank;
 $('setup-apply').textContent='Suivant';
 $('setup-sip-question').hidden=!blank||!wizardVerified;
 $('setup-sip-yes').disabled=busy||!wizardVerified;
 $('setup-recovery').disabled=busy||!wizardVerified;
 $('setup-apply').hidden=!!blank&&!wizardSipKnown;
 const picked=wizardRows.filter(r=>r.check?.checked);
 $('setup-apply').disabled=busy||!d||(blank&&(!wizardSipKnown||!wizardVerified||picked.length===0||picked.length>32));
 $('setup-finish').disabled=busy||!setupReady()||!$('setup-dmss-tested').checked||!$('setup-door-tested').checked;
 $('setup-automation-status').textContent=setupAutomationsReady(d)?'Surveillance cloud, réparation et sauvegarde automatiques activées.':'Automatismes non confirmés : revenez à l’étape Portier VTO.';
}
function setWizardStep(step){
 wizardStep=Math.max(0,Math.min(4,step));
 $('setup-step-0').hidden=wizardStep!==0;$('setup-progress').hidden=wizardStep===0;
 for(let i=1;i<=4;i++){
  const nav=$('setup-nav-'+i);
  $('setup-step-'+i).hidden=i!==wizardStep;
  nav.className=i<wizardStep?'done':'';
  nav.setAttribute('aria-current',i===wizardStep?'step':'false');
 }
 setupControls();
 if(wizardStep===4&&!busy&&loaded)setTimeout(()=>{if(!busy&&wizardStep===4)load()},0);
}
function setupRenderRooms(){
 const list=$('setup-room-list');list.replaceChildren();wizardRows=[];wizardSipKnown=false;
 if(!wizardState?.setup_required){
  $('setup-rooms-title').textContent='Comptes SIP existants';
  $('setup-rooms-note').textContent='Ces comptes sont déjà configurés. L’assistant les conserve.';
  for(const item of wizardState?.rooms||[]){
   const row=document.createElement('div'),label=document.createElement('strong'),status=document.createElement('span');
   row.className='setup-room-choice';label.textContent='Chambre '+item.room;
   status.textContent=item.registered===true?'Enregistrée SIP':item.registered===false?'Non enregistrée':'Non vérifiée';
   status.className=item.registered===true?'history-good':item.registered===false?'history-bad':'history-neutral';
   row.append(label,status);list.append(row);
  }
 }else{
  $('setup-rooms-title').textContent='Associer les logements au boîtier InterLink';
  $('setup-rooms-note').textContent='Les chambres compatibles détectées sur votre portier.';
  for(const room of wizardVerified?.rooms||[]){
   const row=document.createElement('div'),label=document.createElement('label'),check=document.createElement('input'),number=document.createElement('span'),password=document.createElement('input');
   row.className='setup-room-choice';label.className='setup-check';check.type='checkbox';number.textContent='Chambre '+room;
   password.type='password';password.maxLength=128;password.autocomplete='new-password';password.placeholder='Mot de passe SIP';password.disabled=true;password.required=true;password.setAttribute('aria-label','Mot de passe SIP chambre '+room);
   label.append(check,number);row.append(label,password);list.append(row);check.hidden=true;check.disabled=true;password.hidden=true;wizardRows.push({room,check,password});
   check.onchange=()=>{password.disabled=!wizardSipKnown||!check.checked;if(!check.checked)password.value='';setupControls()};
  }
 }
 setupControls();
}
function setupInfo(d){
 if(!d)return;
 const first=!wizardState,topology=JSON.stringify([d.ip,d.port,d.rooms.map(r=>r.room)]);
 const changed=topology!==wizardTopology;
 wizardState=d;wizardTopology=topology;
 const blank=!!d.setup_required,done=Number.isFinite(d.setup_completed);
 $('setup-intro').textContent=blank?'Première configuration du boîtier InterLink, sans écraser un compte existant.':'Contrôle et validation de la configuration existante. Les comptes SIP sont conservés.';
 $('setup-badge').textContent=done?'Installation validée':blank?'À configurer':'Configuré · tests à valider';
 $('setup-badge').className='live-pill '+(done?'ok':'');
 $('setup-net-ip').textContent=d.network?.ip||'Non détectée';
 $('setup-net-mode').textContent=d.network?.mode||'Non déterminé';
 $('setup-net-gateway').textContent=d.network?.gateway||'Non détectée';
 $('setup-network-note').textContent=blank?'Connectez le VTO et InterLink au même réseau local. Le DHCP suffit pour la première configuration. Vous pourrez régler l’adresse fixe après le premier enregistrement SIP.':'Vérifiez l’adresse du boîtier InterLink. Pour changer le mode IPv4, utilisez la rubrique Réseau et sa confirmation avec retour arrière.';
 $('setup-vto-ip').readOnly=!blank;$('setup-vto-port').readOnly=!blank;
 if(first||changed){
  setupClearSecrets();
  $('setup-name').value=d.hardware?.name||'InterLink';
  $('setup-vto-ip').value=d.ip||'';$('setup-vto-port').value=d.port||5060;
  $('setup-pin').value=d.vto?.fingerprint||'';$('setup-vto-user').value=d.vto?.username||'admin';
  $('setup-confirm-pin').checked=false;$('setup-portier').checked=false;
  $('setup-dmss-tested').checked=false;$('setup-door-tested').checked=false;
  $('setup-vto-result').textContent='Aucune lecture effectuée.';
  $('setup-pin-info').textContent=d.vto?.fingerprint?'Empreinte précédemment mémorisée : confirmez sa concordance avant toute nouvelle lecture.':'L’empreinte lue n’est pas encore vérifiée. Comparez-la à celle du certificat du VTO.';
  if(wizardStep===3)setupRenderRooms();
 }
 const yes=d.rooms.filter(r=>r.registered===true).length;
 $('setup-sip-state').textContent=d.rooms.length?yes+' / '+d.rooms.length+' enregistrés':'À configurer';
 $('setup-sip-state').className='diag-value '+(setupReady()?'ok':'warn');
 $('setup-boot-state').textContent=d.service.enabled?'Activé':'Non activé';
 $('setup-boot-state').className='diag-value '+(d.service.enabled?'ok':'bad');
 $('setup-cloud-state').textContent=!d.cloud?.configured?'Non activé':d.cloud?.p2p==='online'&&d.cloud?.paas==='online'?'En ligne':'À contrôler';
 $('setup-cloud-state').className='diag-value '+(d.cloud?.p2p==='online'&&d.cloud?.paas==='online'?'ok':'warn');
 const list=$('setup-live-rooms');list.replaceChildren();
 for(const r of d.rooms){
  const li=document.createElement('li'),label=document.createElement('strong'),status=document.createElement('span');label.textContent='Chambre '+r.room;
  status.textContent=r.registered===true?'Enregistrée SIP':r.registered===false?'Non enregistrée':'État indisponible';status.className=r.registered===true?'history-good':r.registered===false?'history-bad':'history-neutral';li.append(label,status);list.append(li);
 }
 $('setup-validation-note').textContent=!setupAutomationsReady(d)?'Configurez les trois automatismes à l’étape Portier VTO.':setupReady()?'Tous les comptes SIP sont inscrits et le démarrage automatique est actif. Les appels DMSS doivent être testés manuellement.':!d.service.enabled?'Le démarrage automatique SIP n’est pas actif. Vérifiez le préinstallateur du boîtier avant de valider.':'Attendez l’enregistrement de tous les comptes SIP. Vérifiez les mots de passe et le réseau si nécessaire.';
 $('setup-complete-note').textContent=done?'Validation manuelle enregistrée le '+monitorDate(d.setup_completed)+'.':'Aucune validation manuelle enregistrée pour cette configuration.';
 if(!gateInitialized){gateInitialized=true;gateActive=d.setup_gate==='active';
  if(gateActive){
   if(activeTab==='sauvegardes')gateBranch='restore';
   else if(activeTab==='logements'&&activeSub==='recovery')gateBranch='recovery';
   else selectTabs('installation');
   if(!blank)setWizardStep(setupAutomationsReady(d)?4:2);else setWizardStep(0);
  }
 }else if(d.setup_gate==='active'&&!gateActive){gateActive=true;selectTabs('installation');setWizardStep(blank?0:setupAutomationsReady(d)?4:2)}
 else if(d.setup_gate==='complete'||d.setup_gate==='cancelled'){if(gateActive){gateActive=false;selectTabs('accueil')}else gateActive=false;}
 gateNavigation();setupControls();
}
function setupTargetData(){
 for(const id of ['setup-vto-ip','setup-vto-port'])if(!$(id).reportValidity())throw Error('Renseignez l’IPv4 et le port SIP du VTO.');
 return {ip:$('setup-vto-ip').value.trim(),port:Number($('setup-vto-port').value)};
}
function setupCredentialData(){
 const data=setupTargetData();
 for(const id of ['setup-pin','setup-vto-user'])if(!$(id).reportValidity())throw Error('Renseignez le certificat et les identifiants du VTO.');
 if(!$('setup-portier').checked||!$('setup-confirm-pin').checked)throw Error('Confirmez la préparation du VTO et la comparaison de son certificat.');
 return {...data,fingerprint:$('setup-pin').value,username:$('setup-vto-user').value,admin_password:requireVtoPassword(data.ip,$('setup-pin').value,$('setup-vto-user').value,'setup-vto-pass'),portier_confirmed:true,pin_confirmed:true};
}
async function setupOperation(message,fn){
 if(busy)return;
 busy=true;document.querySelectorAll('button').forEach(b=>b.disabled=true);setupFeedback(message);
 try{await fn()}
 catch(e){setupFeedback(e.message,true)}
 finally{busy=false;document.querySelectorAll('button').forEach(b=>b.disabled=false);setupControls();load()}
}
function setupInvalidate(){
 wizardVerified=null;wizardSipKnown=false;$('setup-vto-result').textContent='Vérification à refaire.';
 if(wizardStep===3&&wizardState?.setup_required)setWizardStep(2);
}
for(const id of ['setup-vto-ip','setup-vto-port','setup-pin','setup-vto-user','setup-vto-pass']){
 const el=$(id);el.oninput=()=>{if(id==='setup-pin'||id==='setup-vto-ip')$('setup-confirm-pin').checked=false;setupInvalidate()};
}
$('setup-portier').onchange=setupInvalidate;$('setup-confirm-pin').onchange=setupInvalidate;
$('setup-next-1').onclick=()=>setupOperation('Enregistrement du nom…',async()=>{
 if(!$('setup-name').reportValidity())throw Error('Renseignez le nom du boîtier.');
 const name=$('setup-name').value.trim();
 if(name!==wizardState?.hardware?.name){const d=await request('/api/name',{name});render(d)}
 setWizardStep(2);setupFeedback('');
});
$('setup-discover').onclick=()=>setupOperation('Recherche des portiers sur le réseau local…',async()=>{
 const list=$('setup-discovery-list'),status=$('setup-discovery-status');
 list.replaceChildren();status.textContent='Recherche en cours…';
 let result;
 try{result=await request('/api/setup/discover',{})}
 catch(e){status.textContent='Recherche indisponible. La saisie manuelle reste possible.';throw e}
 status.textContent=result.devices.length
  ?result.devices.length+' VTO détecté(s) sur '+result.interface+' · '+result.address+'. Modèles et adresses déclarés, non vérifiés.'
  :'Aucun VTO identifié sur '+result.interface+' · '+result.address+'. '+(result.possible?.length?'Appareils HTTPS possibles ci-dessous : vérifiez leur identité.':'Vous pouvez saisir l’adresse IP manuellement.');
 for(const device of [...result.devices,...(result.possible||[])]){
  const row=document.createElement('div'),label=document.createElement('strong');
  row.className='setup-room-choice';label.textContent=device.model+' · '+device.ip;row.append(label);
  if(wizardState?.setup_required){
   const button=document.createElement('button');button.type='button';button.textContent='Utiliser cette IP';
   button.onclick=()=>{
    if(busy||!wizardState?.setup_required)return;
    if($('setup-vto-ip').value!==device.ip){
     setupClearSecrets();$('setup-vto-ip').value=device.ip;$('setup-pin').value='';$('setup-confirm-pin').checked=false;$('setup-portier').checked=false;
     $('setup-pin-info').textContent='Lisez puis comparez l’empreinte HTTPS du VTO sélectionné.';
     setupInvalidate();
    }
    setupFeedback('Adresse renseignée. Vérifiez le port SIP et lisez l’empreinte du certificat.');
   };
   button.disabled=busy;row.append(button);
  }else{
   const note=document.createElement('span');note.className='mini';
   note.textContent=device.ip===wizardState?.ip?'VTO configuré':'Autre VTO · configuration conservée';row.append(note);
  }
  list.append(row);
 }
 setupFeedback('');
});
$('setup-read-pin').onclick=()=>setupOperation('Lecture du certificat HTTPS, sans transmettre de mot de passe…',async()=>{
 const data=setupTargetData(),result=await request('/api/setup/certificate',data);
 if(result.ip!==data.ip)throw Error('Adresse VTO modifiée.');
 $('setup-pin').value=result.fingerprint;$('setup-confirm-pin').checked=false;setupInvalidate();
 $('setup-pin-info').textContent='Empreinte candidate non vérifiée. Comparez-la à celle du certificat consulté séparément avant de cocher la confirmation.';
 setupFeedback('Empreinte lue. Comparez-la avant de continuer.');
});
$('setup-verify').onclick=()=>setupOperation('Connexion au VTO, lecture des logements et activation des automatismes…',async()=>{
 const target=setupTargetData();
 const observed=await request('/api/setup/certificate',target);
 if(observed.ip!==target.ip)throw Error('Adresse VTO modifiée.');
 const saved=wizardState?.ip===target.ip?wizardState?.vto?.fingerprint:'';
 const normal=v=>String(v||'').replace(/[\s:]/g,'').toUpperCase();
 if(saved&&normal(saved)!==normal(observed.fingerprint))throw Error('Certificat VTO changé : vérifiez son identité indépendamment avant toute connexion.');
 if($('setup-confirm-pin').checked&&normal($('setup-pin').value)!==normal(observed.fingerprint))throw Error('Le certificat VTO ne correspond pas à celui vérifié.');
 if(!$('setup-confirm-pin').checked&&!saved){
  if(!confirm('Première connexion au VTO '+target.ip+'. Confirmez que cette adresse correspond bien à votre portier sur un réseau de confiance. Pour une vérification indépendante du certificat, utilisez le mode expert.'))throw Error('Connexion annulée.');
 }
 $('setup-pin').value=observed.fingerprint;$('setup-confirm-pin').checked=true;
 const data=setupCredentialData();let result;
 try{result=await request('/api/setup/verify',data)}catch(e){$('setup-vto-pass').value='';throw e}finally{delete data.admin_password}
 if(result.automations_ready!==true)throw Error('Les automatismes ne sont pas confirmés. Réessayez.');
 wizardVerified=result;
 $('setup-vto-result').textContent=result.rooms.length+' chambre(s) VTH publique(s) compatible(s).';
 if(wizardState?.setup_required&&!result.rooms.length){$('setup-vto-pass').value='';wizardVerified=null;throw Error('Aucune chambre compatible. Ajoutez au moins une chambre VTH publique dans Dahua, puis relancez la vérification.')}
 if(cachedVto(data.ip,data.fingerprint,data.username))$('setup-vto-pass').value='';syncCredentials();
 setupRenderRooms();setWizardStep(3);setupFeedback('Connexion vérifiée. Surveillance cloud, réparation et sauvegarde automatiques activées.');
});
$('setup-sip-yes').onclick=()=>{
 if(busy||!wizardVerified||!wizardState?.setup_required)return;
 wizardSipKnown=true;
 $('setup-rooms-note').textContent='Sélectionnez les chambres à configurer et renseignez leurs mots de passe SIP. Les fiches du VTO ne sont pas modifiées.';
 for(const r of wizardRows){r.check.hidden=false;r.check.disabled=false;r.password.hidden=false;r.password.disabled=!r.check.checked;}
 setupControls();
};
$('setup-apply').onclick=()=>{
 if(busy||!wizardState)return;
 if(!wizardState.setup_required){setWizardStep(4);setupFeedback('');return}
 if(!wizardVerified||!wizardSipKnown)return;
 const selected=wizardRows.filter(r=>r.check.checked);
 if(selected.length<1||selected.length>32){setupFeedback('Sélectionnez de 1 à 32 chambres.',true);return}
 for(const row of selected)if(!row.password.reportValidity()){setupFeedback('Saisissez le mot de passe SIP de chaque chambre choisie.',true);return}
 if(!confirm('Créer '+selected.length+' compte(s) SIP sur le boîtier InterLink ? Aucune chambre du VTO ne sera modifiée.'))return;
 return setupOperation('Nouvelle vérification du VTO et enregistrement SIP…',async()=>{
  let data;
  try{
   data={...setupCredentialData(),rooms:selected.map(r=>({room:r.room,password:r.password.value})),confirm:true};
   const result=await request('/api/setup/apply',data);render(result);setupClearSecrets();setWizardStep(4);
   setupFeedback('Comptes SIP créés. Vérifiez leur inscription avant de tester DMSS.');
  }catch(e){setupClearSecrets();setWizardStep(2);throw e}
  finally{if(data){delete data.admin_password;for(const r of data.rooms)delete r.password}}
 });
};
$('setup-back-2').onclick=()=>{if(!busy){setupClearSecrets();setWizardStep(1);setupFeedback('')}};
$('setup-back-3').onclick=()=>{if(!busy){setWizardStep(2);setupFeedback('')}};
$('setup-back-4').onclick=()=>{if(!busy){setupRenderRooms();setWizardStep(3);setupFeedback('')}};
$('setup-dmss-tested').onchange=setupControls;$('setup-door-tested').onchange=setupControls;
$('setup-finish').onclick=()=>setupOperation('Enregistrement de la validation manuelle…',async()=>{
 if(!setupReady()||!$('setup-dmss-tested').checked||!$('setup-door-tested').checked)throw Error('Terminez les vérifications avant de valider.');
 const d=wizardState,result=await request('/api/setup/finish',{ip:d.ip,port:d.port,rooms:d.rooms.map(r=>r.room),dmss_tested:true,door_tested:true});render(result);
 gateActive=false;gateNavigation();selectTabs('accueil');flash('Installation validée. Vous pouvez relancer l’assistant depuis Système > Maintenance.');
});
let recState=null,recRows=[],recRead=null,recKey='';
function recFeedback(message,error=false){const e=$('rec-feedback');e.className='notice'+(error?' error':'');e.style.display=message?'block':'none';e.textContent=message;}
function recSelected(){return recRows.filter(r=>r.check?.checked);}
function recClear(){recRows=[];recRead=null;$('rec-rooms').replaceChildren();$('rec-list-empty').hidden=false;$('rec-authorize').checked=false;recControls();}
function recControls(){
 const pending=recState?.recovery_pending,selected=recSelected(),n=selected.length;
 const total=new Set([...(recState?.rooms||[]).map(r=>r.room),...selected.map(r=>r.room)]).size;
 $('rec-scan').disabled=busy||!recState||!!pending;$('rec-read-pin').disabled=busy||!recState||!!pending;
 $('rec-apply').disabled=busy||!!pending||!n||total>32||!$('rec-authorize').checked||!recRead;
 $('rec-apply').textContent=n>1?'Reprendre les '+n+' logements':n===1?'Reprendre le logement':'Reprendre la sélection';
 $('rec-count').textContent=n+' logement(s) sélectionné(s)'+(total>32?' — limite de 32 comptes dépassée.':'');
 $('rec-select-all').disabled=busy||!!pending||!recRows.length;$('rec-select-none').disabled=busy||!!pending||!recRows.length;
 for(const r of recRows)r.check.disabled=busy||!!pending;
 for(const id of ['rec-ip','rec-port','rec-pin','rec-user','rec-pass','rec-pin-confirm','rec-authorize'])$(id).disabled=busy||!!pending;
 $('rec-pending').hidden=!pending;
 $('rec-finish').disabled=busy||!pending||!!pending.blocked;
 $('rec-finish').textContent=pending?.kind==='batch'?'Finaliser les comptes locaux':'Finaliser le compte local';
 $('rec-pending-note').textContent=pending?.blocked?'Dossier de reprise non valide. Ne modifiez pas le VTO.':
  pending?.kind==='batch'?(pending.confirmed+'/'+pending.requested+' écritures VTO confirmées. '+(pending.uncertain?'Résultat non confirmé pour '+pending.uncertain+'. Vérifiez cette chambre côté Dahua avant de finaliser. ':'')+'Comptes à finaliser : '+pending.rooms.join(', ')+'. Les logements non traités restent inchangés. Aucune écriture VTO ne sera répétée.'):
  pending?.phase==='confirmed'?'Mot de passe VTO modifié ; le compte local '+pending.room+' reste à finaliser.':
  pending?'Commande VTO envoyée pour '+pending.room+'. Vérifiez la fiche Dahua avant de finaliser le compte local ; aucune écriture VTO ne sera répétée.':'';
}
function recInfo(d){
 recState=d;const key=JSON.stringify([d.ip,d.port,d.vto?.fingerprint,d.vto?.username,d.rooms.map(r=>r.room)]);
 if(key!==recKey){recKey=key;
  if(d.ip){$('rec-ip').value=d.ip;$('rec-port').value=d.port;$('rec-ip').readOnly=true;$('rec-port').readOnly=true;
   $('rec-pin').value=d.vto?.fingerprint||'';$('rec-user').value=d.vto?.username||'admin';$('rec-pin-confirm').checked=!!d.vto?.fingerprint;
  }else{$('rec-ip').readOnly=false;$('rec-port').readOnly=false;if(vtoSession){$('rec-ip').value=vtoSession.ip;$('rec-pin').value=vtoSession.fingerprint;$('rec-user').value=vtoSession.username;$('rec-pin-confirm').checked=true;}}
  recClear();
 }
 recControls();syncCredentials();
}
function recTarget(){
 for(const id of ['rec-ip','rec-port'])if(!$(id).reportValidity())throw Error('Renseignez l’IPv4 et le port SIP du VTO.');
 return {ip:$('rec-ip').value.trim(),port:Number($('rec-port').value)};
}
function recData(){
 const data=recTarget();
 for(const id of ['rec-pin','rec-user'])if(!$(id).reportValidity())throw Error('Renseignez les accès Dahua.');
 if(!$('rec-pin-confirm').checked)throw Error('Vérifiez le certificat HTTPS avant de poursuivre.');
 return {...data,fingerprint:$('rec-pin').value,username:$('rec-user').value,admin_password:requireVtoPassword(data.ip,$('rec-pin').value,$('rec-user').value,'rec-pass'),pin_confirmed:true};
}
async function recVerifyCertificate(){
 const target=recTarget();
 const observed=await request('/api/setup/certificate',target);
 if(observed.ip!==target.ip)throw Error('Adresse VTO modifiée.');
 const actual=normalizedPin(observed.fingerprint);
 if(!/^[A-F0-9]{64}$/.test(actual))throw Error('Certificat VTO non reconnu.');
 const saved=recState?.ip===target.ip?normalizedPin(recState?.vto?.fingerprint):'';
 const session=vtoSession?.ip===target.ip?normalizedPin(vtoSession.fingerprint):'';
 if((saved&&saved!==actual)||(session&&session!==actual)||($('rec-pin-confirm').checked&&normalizedPin($('rec-pin').value)!==actual)){
   $('rec-pin-confirm').checked=false;recClear();throw Error('Certificat VTO changé. Aucune reprise autorisée. Vérifiez son identité indépendamment.');
 }
 if(!saved&&!session&&!$('rec-pin-confirm').checked&&!confirm('Première connexion au VTO '+target.ip+'. Confirmez que cette adresse correspond à votre portier sur un réseau de confiance. Pour une vérification indépendante, utilisez le mode expert.'))throw Error('Connexion annulée.');
 $('rec-pin').value=actual;$('rec-pin-confirm').checked=true;syncCredentials();
}
async function recRun(message,fn){
 if(busy)return;
 if(dirty){recFeedback('Enregistrez ou annulez les modifications SIP non appliquées.',true);return}
 busy=true;document.querySelectorAll('button').forEach(b=>b.disabled=true);recControls();recFeedback(message);
 try{await fn()}catch(e){recFeedback(e.message,true)}
 finally{busy=false;document.querySelectorAll('button').forEach(b=>b.disabled=false);recControls();syncCredentials();load(true)}
}
function recSelectionChanged(){$('rec-authorize').checked=false;recControls();}
for(const id of ['rec-ip','rec-port','rec-pin','rec-user','rec-pass'])$(id).oninput=()=>{if(id==='rec-ip'||id==='rec-pin')$('rec-pin-confirm').checked=false;recClear()};
$('rec-pin-confirm').onchange=recClear;$('rec-authorize').onchange=recControls;
$('rec-select-all').onclick=()=>{if(busy)return;if(recRows.some(r=>!r.local)&&!confirm('Sélectionner aussi les logements qui ne sont pas dans ce boîtier InterLink ? Ne reprenez jamais un logement encore utilisé par un autre équipement.'))return;for(const r of recRows)r.check.checked=true;recSelectionChanged()};
$('rec-select-none').onclick=()=>{if(busy)return;for(const r of recRows)r.check.checked=false;recSelectionChanged()};
$('rec-read-pin').onclick=()=>recRun('Lecture du certificat sans identifiants…',async()=>{
 const data=recTarget(),d=await request('/api/setup/certificate',data);
 const previous=recState?.ip===data.ip?normalizedPin(recState?.vto?.fingerprint):'';
 const session=vtoSession?.ip===data.ip?normalizedPin(vtoSession.fingerprint):'';
 if((previous&&previous!==normalizedPin(d.fingerprint))||(session&&session!==normalizedPin(d.fingerprint)))throw Error('Certificat VTO changé. Aucune reprise autorisée.');
 $('rec-pin').value=d.fingerprint;$('rec-pin-confirm').checked=false;recClear();syncCredentials();
 recFeedback('Empreinte candidate. Comparez-la sur le VTO puis cochez la confirmation.');
});
$('rec-scan').onclick=()=>recRun('Vérification du certificat et lecture des logements…',async()=>{
 await recVerifyCertificate();
 const data=recData();let d;try{d=await request('/api/recovery/scan',data)}finally{delete data.admin_password}
 recClear();recRows=d.rooms||[];recRead={ip:data.ip,port:data.port,pin:data.fingerprint,user:data.username};
 for(const r of recRows){const row=document.createElement('label'),check=document.createElement('input'),name=document.createElement('span'),tag=document.createElement('span');row.className='rec-room';check.type='checkbox';check.setAttribute('aria-label','Reprendre la chambre '+r.room);name.textContent='Chambre '+r.room;tag.textContent=r.local?'Déjà dans InterLink':'Non configurée ici';tag.className='mini';row.append(check,name,tag);$('rec-rooms').append(row);r.check=check;check.onchange=recSelectionChanged}
 $('rec-list-empty').hidden=!!recRows.length;recFeedback(recRows.length+' logement(s) compatible(s) sur '+d.total+' fiches. Sélectionnez les logements à reprendre.');
});
$('rec-apply').onclick=()=>{
 if(busy)return;
 const selected=recSelected(),n=selected.length;
 if(!n||!$('rec-authorize').checked||!recRead)return;
 const names=selected.map(r=>r.room).join(', ');
 if(!confirm('Reprendre uniquement '+(n===1?'la chambre ':'les chambres ')+names+' ? Leurs anciens mots de passe SIP seront remplacés. Les appels seront brièvement interrompus.'))return;
 return recRun(n>1?'Reprise groupée en cours… Ne fermez pas la page. Les comptes seront configurés ensemble à la fin.':'Modification contrôlée du mot de passe SIP et configuration locale…',async()=>{
  let data;
  try{
   data={...recData(),existing_rooms:recState.rooms.map(r=>r.room)};
   if(data.ip!==recRead.ip||data.port!==recRead.port||data.fingerprint!==recRead.pin||data.username!==recRead.user)throw Error('Relisez les logements avant de continuer.');
   const path=n===1?'/api/recovery/apply':'/api/recovery/batch';
   if(n===1)Object.assign(data,{room:selected[0].room,recno:selected[0].recno,confirm:'REPRENDRE '+selected[0].room});
   else Object.assign(data,{targets:selected.map(r=>({room:r.room,recno:r.recno})),confirm:'REPRENDRE '+n+' LOGEMENTS'});
   const result=await request(path,data);render(result);recFeedback(result.recovery_message);recContinueInstall(result);
  }finally{if(data)delete data.admin_password;$('rec-pass').value='';recClear()}
 });
};
$('rec-finish').onclick=()=>{
 const p=recState?.recovery_pending;if(busy||!p||p.blocked)return;
 const batch=p.kind==='batch',names=batch?p.rooms.join(', '):p.room;
 if(!confirm('Finaliser uniquement les comptes SIP locaux : '+names+' ? Aucune modification du VTO ne sera envoyée. Vérifiez ensuite les inscriptions.'))return;
 return recRun('Finalisation locale…',async()=>{const result=await request('/api/recovery/finish',{confirm:batch?'FINALISER GROUPE':'FINALISER '+p.room});render(result);recFeedback(result.recovery_message);recContinueInstall(result)});
};
function recContinueInstall(result){
 if(!gateActive||gateBranch!=='recovery'||result.recovery_pending||!result.rooms?.length)return;
 const message=result.recovery_message||'Logements repris.';
 selectTabs('installation');setWizardStep(4);setupFeedback(message+' Vérifiez les inscriptions SIP et les appels DMSS.');
}
$('setup-recovery').onclick=()=>{
 if(busy||!wizardVerified||!wizardState?.setup_required)return;
 $('rec-ip').value=$('setup-vto-ip').value;$('rec-port').value=$('setup-vto-port').value;
 $('rec-pin').value=$('setup-pin').value;$('rec-pin-confirm').checked=$('setup-confirm-pin').checked;$('rec-user').value=$('setup-vto-user').value;
 $('rec-pass').value='';recClear();gateBranch='recovery';selectTabs('logements','recovery');syncCredentials();
 if(cachedVto($('rec-ip').value,$('rec-pin').value,$('rec-user').value))return $('rec-scan').onclick();
 recFeedback('La session Dahua a expiré. Saisissez le mot de passe pour relancer la lecture.');

};

for(const id of ['vto-pin','vto-user','setup-vto-ip','setup-pin','setup-vto-user','rec-ip','rec-pin','rec-user','cloud-user'])$(id).addEventListener('input',syncCredentials);
$('vto-login-skip').onclick=()=>{$('vto-login-password').value='';$('vto-login').close()};
$('vto-login').addEventListener('cancel',()=>{$('vto-login-password').value=''});
$('vto-login-ok').onclick=async()=>{if(busy)return;const d=wizardState,password=$('vto-login-password').value;if(!password||!d?.ip)return;busy=true;$('vto-login-ok').disabled=true;$('vto-login-skip').disabled=true;$('vto-login-status').textContent='Authentification…';try{const result=await request('/api/vto/check',{ip:d.ip,fingerprint:d.vto.fingerprint,username:d.vto.username,admin_password:password});render(result);$('vto-login').close()}catch(e){$('vto-login-status').textContent=e.message}finally{$('vto-login-password').value='';busy=false;$('vto-login-ok').disabled=false;$('vto-login-skip').disabled=false;syncCredentials()}};
$('setup-new').onclick=()=>{if(!busy)setWizardStep(1)};
$('setup-choice-back').onclick=()=>{if(!busy)setWizardStep(0)};
$('setup-restore-link').onclick=()=>{if(!busy){gateBranch='restore';selectTabs('sauvegardes')}};
$('gate-back').onclick=()=>{if(!busy){const branch=gateBranch;if(branch==='recovery'&&recState?.recovery_pending){recFeedback('Finalisez la reprise en attente avant de continuer.',true);return;}selectTabs('installation');setWizardStep(wizardState?.rooms.length?(setupAutomationsReady(wizardState)?4:2):branch==='recovery'?2:0)}};
$('setup-cancel').onclick=()=>{if(busy||!confirm('Annuler l’installation ? Les réglages déjà enregistrés sont conservés.'))return;setupOperation('Annulation…',async()=>{const d=await request('/api/setup/gate',{status:'cancelled'});render(d);gateActive=false;gateNavigation();selectTabs('accueil');flash('Installation annulée. Vous pouvez la relancer depuis Système > Maintenance.')})};
$('setup-relaunch').onclick=async()=>{
 if(busy)return;
 if(dirty){flash('Enregistrez ou annulez les modifications SIP avant de lancer l’installation.',true);return}
 busy=true;
 try{const d=await request('/api/setup/gate',{status:'active'});gateActive=true;render(d);selectTabs('installation');setWizardStep(0)}
 catch(e){flash(e.message,true)}
 finally{busy=false;setupControls();load()}
};
$('setup-demo').onclick=()=>{if(DEMO_MODE){location.reload();return}window.open('/demo-installation','_blank','noopener')};
setWizardStep(0);

let localPollBusy=false;
setInterval(async()=>{
 if(busy||localPollBusy||!loaded||!diagData?.local?.target||diagData.local.time||document.hidden)return;
 localPollBusy=true;try{const d=await request('/api/connectivity/state');diagnosticInfo(d.connectivity)}catch(e){}finally{localPollBusy=false}
},1000);
load();setInterval(()=>{if(!busy&&activeTab==='installation'&&wizardStep===4)load()},2000);setInterval(()=>{if(!busy&&!(activeTab==='installation'&&wizardStep===4))load()},15000);
</script></body></html>"""

DEMO_JS = 'const DEMO_MODE=true;\nconst demoState={"ip":"","port":5060,"rooms":[],"setup_required":true,"setup_gate":"active","setup_completed":null,"vto":{"fingerprint":"","username":"admin"},"vto_session":null,"csrf":"simulation","version":"1.0.0","service":{"active":true,"enabled":true,"memory":68.5,"memory_peak":75},"update":{"available":true},"monitor":{"auto":false,"valid":true,"status":"starting","message":"Premier contrôle en attente.","last_check":null,"reachable":null,"registered":null,"total":null,"attempts":0,"max_attempts":2,"events":[]},"connectivity":{"enabled":true,"valid":true,"local":{"target":"","local":"unknown","vto":null,"interface":null,"address":null,"time":null},"internet":{"status":"unknown","endpoint":null,"time":null}},"cloud":{"configured":false,"valid":true,"enabled":false,"can_enable":false,"username":"admin","phase":"disabled","message":"Surveillance cloud à activer.","p2p":"unknown","paas":"unknown","last_check":null},"diagnostic_history":{"valid":true,"limit":300,"events":[]},"backup":false,"auto_backup":{"configured":false,"legacy":false,"mirror_authorized":false,"enabled":false,"valid":true,"state":"off","message":"Sauvegarde automatique non activée.","elapsed":0,"required":180,"latest":null,"previous":null,"mirror":{"state":"disabled","message":"Copie avec clé physique non autorisée. Les fichiers restent sur Linux."}},"recovery_pending":null,"hardware":{"name":"InterLink démonstration","hostname":"interlink-demo","cpu_pct":10,"ram_used":100,"ram_total":1024,"disk_used":1,"disk_total":10,"temperature":40,"uptime":42,"addresses":["end0 · 192.168.10.20/24"]},"network":{"ip":"192.168.10.20","mode":"DHCP","gateway":"192.168.10.1","control":{"available":false}},"live":false};\nconst demoIP=\'192.168.10.30\',demoPin=\'AB\'.repeat(32);\nlet demoVerified=false,demoSamples=0;\nasync function demoRequest(path,body){\n const d=demoState,b=body||{};\n switch(path){\n case \'/api/state\':\n  if(d.rooms.length){demoSamples++;if(demoSamples>=2)d.rooms.forEach(r=>r.registered=true)}\n  break;\n case \'/api/name\':d.hardware.name=String(b.name||\'InterLink démonstration\');break;\n case \'/api/setup/discover\':return {interface:\'Simulation\',address:\'192.168.10.20\',devices:[{ip:demoIP,model:\'VTO de démonstration\'}],possible:[]};\n case \'/api/setup/certificate\':return {ip:demoIP,fingerprint:demoPin};\n case \'/api/setup/verify\':\n  if(b.ip!==demoIP||b.fingerprint.replace(/[\\s:]/g,\'\').toUpperCase()!==demoPin||(!demoVerified&&b.admin_password!==\'demo\'))throw Error(\'Simulation : utilisez le VTO fictif 192.168.10.30 et le mot de passe demo.\');\n  demoVerified=true;d.vto_session={ip:demoIP,fingerprint:demoPin,username:b.username};\n  Object.assign(d.cloud,{configured:true,enabled:true,can_enable:true,phase:\'ready\',p2p:\'online\',paas:\'online\',message:\'Surveillance fictive activée.\'});\n  d.monitor.auto=true;Object.assign(d.auto_backup,{configured:true,enabled:true,state:\'waiting\',message:\'Sauvegarde fictive activée.\'});\n  return {ip:demoIP,port:5060,rooms:[\'9901\',\'9902\'],automations_ready:true,vto_session:d.vto_session};\n case \'/api/setup/apply\':\n  if(!demoVerified||!b.rooms?.length)throw Error(\'Vérifiez le VTO et sélectionnez des logements.\');\n  d.ip=demoIP;d.vto={fingerprint:demoPin,username:d.vto_session.username};d.rooms=b.rooms.map(r=>({room:r.room,has_password:true,registered:false}));d.setup_required=false;demoSamples=0;Object.assign(d.connectivity.local,{target:demoIP,local:\'ready\',vto:true,interface:\'Simulation\',address:d.network.ip,time:Math.floor(Date.now()/1000)});Object.assign(d.connectivity.internet,{status:\'ok\',endpoint:\'Simulation\',time:Math.floor(Date.now()/1000)});break;\n case \'/api/recovery/scan\':\n  if(!demoVerified||b.ip!==demoIP||b.fingerprint!==demoPin||b.username!==d.vto_session.username)throw Error(\'Session Dahua fictive non vérifiée.\');\n  return {rooms:[{room:\'9901\',recno:1,local:false},{room:\'9902\',recno:2,local:false}],total:2,pending:null,vto_session:d.vto_session};\n case \'/api/recovery/apply\':\n case \'/api/recovery/batch\': {\n  if(!demoVerified||b.ip!==demoIP||b.fingerprint!==demoPin||b.username!==d.vto_session.username)throw Error(\'Session Dahua fictive non vérifiée.\');\n  const targets=path.endsWith(\'/batch\')?b.targets:[{room:b.room,recno:b.recno}];\n  if(!targets?.length||targets.some(t=>![\'9901\',\'9902\'].includes(t.room)||t.recno!==Number(t.room)-9900))throw Error(\'Sélection fictive invalide.\');\n  d.ip=demoIP;d.vto={fingerprint:demoPin,username:d.vto_session.username};d.rooms=targets.map(t=>({room:t.room,has_password:true,registered:false}));d.setup_required=false;demoSamples=0;\n  Object.assign(d.connectivity.local,{target:demoIP,local:\'ready\',vto:true,interface:\'Simulation\',address:d.network.ip,time:Math.floor(Date.now()/1000)});Object.assign(d.connectivity.internet,{status:\'ok\',endpoint:\'Simulation\',time:Math.floor(Date.now()/1000)});\n  d.recovery_message=\'Simulation : logements repris.\';break;\n }\n case \'/api/setup/finish\':\n  if(!d.rooms.length||!d.rooms.every(r=>r.registered)||!b.dmss_tested||!b.door_tested)throw Error(\'Terminez les contrôles fictifs.\');\n  d.setup_gate=\'complete\';d.setup_completed=Math.floor(Date.now()/1000);break;\n case \'/api/setup/gate\':d.setup_gate=b.status;break;\n case \'/api/connectivity/state\':return {connectivity:d.connectivity};\n default:throw Error(\'Cette action n’est pas disponible en simulation ; aucune action réelle effectuée.\');\n }\n return JSON.parse(JSON.stringify(d));\n}\n'
def demo_html():
    html=HTML.replace("const DEMO_MODE=false;",DEMO_JS,1)
    html=html.replace('<main data-loading="true">','<main data-loading="true"><div class="warning" role="status"><strong>SIMULATION — aucune action sur votre boîtier ni le Dahua.</strong> VTO fictif : 192.168.10.30 ; mot de passe Dahua : demo ; mot de passe SIP : demo. <button type="button" onclick="location.reload()">Recommencer</button></div>',1)
    html=html.replace('<form action="/deconnexion" method="post" id="logout-form">','<form hidden id="logout-form">',1)
    html=html.replace('<title>InterLink · Administration locale</title>',"""<title>InterLink · Simulation</title><meta http-equiv="Content-Security-Policy" content="default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; connect-src 'none'; form-action 'none'; base-uri 'none'">""",1)
    return html

LOGIN_HTML=r'''<!doctype html><html lang="fr"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>InterLink — Connexion</title><style>
*{box-sizing:border-box}body{margin:0;min-height:100vh;background:#f1f5f4;color:#142e31;font:16px/1.5 system-ui,sans-serif;display:grid;place-items:center;padding:24px}main{width:min(100%,440px);background:white;border:1px solid #d5e0de;border-radius:15px;overflow:hidden}header{background:#102e31;color:white;padding:25px 30px}header strong{font-size:27px}header p{margin:4px 0;color:#d4e5e3;font-size:14px}section{padding:30px}h1{font-size:23px;margin:0 0 22px}label{display:block;font-weight:600;margin:15px 0 6px}input{width:100%;padding:12px;border:1px solid #c6d4d1;border-radius:7px;font:inherit;color:#142e31}button{width:100%;padding:13px;border:0;border-radius:7px;background:#096c62;color:white;font:inherit;font-weight:700;cursor:pointer;margin-top:22px}a{color:#096c62;font-weight:600}aside{border-top:1px solid #dce5e3;padding-top:20px;margin-top:25px;font-size:14px}aside p{margin:0 0 6px}.err{color:#a0392c;font-size:14px;margin:7px 0 0;line-height:1.35}.help{color:#536b6b;font-size:13px}</style></head><body><main><header><strong>InterLink</strong><p>Administration de votre interphonie IP</p></header><section><h1>Connexion</h1><form method="post" action="/connexion"><label for="user">Utilisateur</label><input id="user" name="user" value="admin" readonly autocomplete="username"><label for="password">Mot de passe</label><input id="password" name="password" type="password" maxlength="128" autocomplete="current-password" required autofocus{{INVALID}}>{{ERROR}}<input type="hidden" name="next" id="next"><button type="submit">Se connecter</button></form><aside><p>Des difficultés à vous connecter ?</p><a href="https://rasip-assistance-technique.faithfulglass16.chatgpt.site" target="_blank" rel="noopener noreferrer">Consulter le site d’assistance InterLink</a><p class="help">Mot de passe oublié : la récupération nécessite un accès physique au boîtier compatible.</p></aside></section></main><script>document.getElementById('next').value=location.hash;</script></body></html>'''
SESSIONS={}
VTO_SESSIONS={}
VTO_CONTEXT=threading.local()
def vto_session_info(token):
    with AUTH_LOCK:
        for old in list(VTO_SESSIONS):
            record=SESSIONS.get(old)
            if not record or time.monotonic()-record[0]>SESSION_MAX or time.monotonic()-record[1]>SESSION_IDLE:
                VTO_SESSIONS.pop(old,None)
        entry=VTO_SESSIONS.get(token)
        return dict(zip(("ip","fingerprint","username"),entry[0])) if entry else None

def vto_session_commit():
    token=getattr(VTO_CONTEXT,"token",None)
    candidate=getattr(VTO_CONTEXT,"candidate",None)
    if token and candidate:
        with AUTH_LOCK:
            if token in SESSIONS:VTO_SESSIONS[token]=candidate

def vto_session_invalidate():
    token=getattr(VTO_CONTEXT,"token",None)
    with AUTH_LOCK:VTO_SESSIONS.pop(token,None)

SESSION_LIMIT=256
SESSION_IDLE=1800
SESSION_MAX=28800

def credential_signature():
    return hashlib.sha256(CREDENTIALS.read_bytes()).digest()

def check_password(user,password):
    try:
        if len(password)>512:return False
        auth=json.loads(CREDENTIALS.read_text())
        digest=hashlib.pbkdf2_hmac('sha256',password.encode(),bytes.fromhex(auth['salt']),auth['rounds']).hex()
        return user=='admin' and hmac.compare_digest(digest,auth['hash'])
    except (ValueError,UnicodeError,KeyError,OSError):return False

class Handler(http.server.BaseHTTPRequestHandler):
    server_version="VTOAdmin"
    sys_version=""
    def log_message(self,*args): pass # jamais de secrets ni de corps de requête dans les logs
    def setup(self):
        self.request.settimeout(15)
        super().setup()
    def headers_common(self):
        self.send_header("Cache-Control","no-store")
        self.send_header("X-Content-Type-Options","nosniff")
        self.send_header("X-Frame-Options","DENY")
        self.send_header("Referrer-Policy","same-origin")
        policy="default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; connect-src 'self'; form-action 'self'; frame-ancestors 'none'; base-uri 'none'"
        if self.path=="/demo-installation":
            policy=policy.replace("connect-src 'self'","connect-src 'none'").replace("form-action 'self'","form-action 'none'")
        self.send_header("Content-Security-Policy",policy)
    def response(self, status, body, ctype="application/json"):
        if isinstance(body,dict): body=json.dumps(body,ensure_ascii=False).encode()
        elif isinstance(body,str): body=body.encode()
        self.send_response(status);self.headers_common();self.send_header("Content-Type",ctype+"; charset=utf-8");self.send_header("Content-Length",str(len(body)));self.end_headers();self.wfile.write(body)
    def host_ok(self):
        if self.headers.get("Host","") in self.server.allowed_hosts:return True
        self.response(403,{"error":"Adresse d'administration non autorisée."});return False
    def browser(self):
        return 'text/html' in self.headers.get('Accept','') and not self.headers.get('Authorization')
    def cookie(self):
        try:
            c=SimpleCookie();c.load(self.headers.get('Cookie','')); t=c.get('interlink_session')
            return t.value if t and re.fullmatch('[0-9a-f]{64}',t.value) else None
        except CookieError:return None
    def session(self):
        t=self.cookie()
        if not t:return False
        try: signature=credential_signature()
        except OSError:return False
        with AUTH_LOCK:
            record=SESSIONS.get(t);now=time.monotonic()
            if not record:return False
            born,last,sig=record
            if now-born>SESSION_MAX or now-last>SESSION_IDLE or not hmac.compare_digest(sig,signature):
                SESSIONS.pop(t,None);VTO_SESSIONS.pop(t,None);return False
            SESSIONS[t]=(born,now,sig);return True
    def attempt(self,user,password):
        peer=self.client_address[0];now=time.monotonic()
        with AUTH_LOCK:
            for k,v in list(AUTH_FAILURES.items()):
                recent=[t for t in v if now-t<60]
                if recent:AUTH_FAILURES[k]=recent
                else:AUTH_FAILURES.pop(k,None)
            if len(AUTH_FAILURES.get(peer,[]))>=5:return 429
            # Reserve the attempt before the expensive hash, including concurrent requests.
            if len(AUTH_FAILURES)>=1024 and peer not in AUTH_FAILURES:return 429
            AUTH_FAILURES.setdefault(peer,[]).append(now)
        if check_password(user,password):
            with AUTH_LOCK:AUTH_FAILURES.pop(peer,None)
            return 200
        return 401
    def login_page(self,status=200,message=''):
        html=LOGIN_HTML.replace('{{ERROR}}','<p class="err" id="login-error" role="alert">'+message+'</p>' if message else '').replace('{{INVALID}}',' aria-describedby="login-error" aria-invalid="true"' if message else '')
        self.response(status,html,'text/html')
    def redirect(self,location,cookie=None):
        self.send_response(303);self.headers_common();self.send_header('Location',location)
        if cookie:self.send_header('Set-Cookie',cookie)
        self.send_header('Content-Length','0');self.end_headers()
    def cookie_header(self,t,age):
        # HTTP is bound to loopback only; keep legacy Basic there, use form sessions on HTTPS.
        return 'interlink_session='+t+'; Path=/; Max-Age='+str(age)+'; Secure; HttpOnly; SameSite=Strict'
    def form_login(self):
        if self.server.scheme!='https' or self.headers.get('Origin')!='https://'+self.headers.get('Host',''):
            self.login_page(403,'Connexion refusée. Rechargez la page de connexion puis réessayez.');return
        try:
            n=int(self.headers.get('Content-Length','0'))
            if not 0<n<=4096 or self.headers.get('Content-Type','').split(';')[0]!='application/x-www-form-urlencoded':raise ValueError
            data=parse_qs(self.rfile.read(n).decode('utf-8'),max_num_fields=3,strict_parsing=True)
            if any(len(v)!=1 for v in data.values()) or set(data)-{'user','password','next'}:raise ValueError
            user=data['user'][0];password=data['password'][0]
            if len(password)>128:raise ValueError
        except (ValueError,KeyError,UnicodeError):self.login_page(400,'Saisie incorrecte.');return
        try: sig=credential_signature()
        except OSError:self.login_page(503,'Connexion indisponible.');return
        status=self.attempt(user,password)
        if status!=200:self.login_page(status,'Trop de tentatives. Réessayez dans une minute.' if status==429 else 'Mot de passe incorrect.');return
        try:
            if not hmac.compare_digest(sig,credential_signature()):raise ValueError
        except (ValueError,OSError):self.login_page(503,'Connexion indisponible.');return
        token=secrets.token_hex(32);now=time.monotonic()
        with AUTH_LOCK:
            VTO_SESSIONS.pop(self.cookie(),None)
            SESSIONS.pop(self.cookie(),None)
            for k,v in list(SESSIONS.items()):
                if now-v[0]>SESSION_MAX or now-v[1]>SESSION_IDLE:SESSIONS.pop(k,None)
            if len(SESSIONS)>=SESSION_LIMIT:SESSIONS.pop(min(SESSIONS,key=lambda k:SESSIONS[k][1]))
            SESSIONS[token]=(now,now,sig)
        fragment=data.get('next',[''])[0]
        if not re.fullmatch(r'#[a-z0-9/-]{1,60}',fragment):fragment=''
        self.redirect('/'+fragment,self.cookie_header(token,SESSION_MAX))
    def authorized(self):
        if not self.host_ok():return False
        if self.session():return True
        header=self.headers.get('Authorization','')
        if header:
            try:
                if not header.startswith('Basic '):raise ValueError
                user,password=base64.b64decode(header[6:],validate=True).decode().split(':',1)
            except (ValueError,UnicodeError):user,password='',''
            status=self.attempt(user,password)
            if status==200:return True
            if status==429:self.response(429,{'error':'Trop de tentatives. Réessaie dans une minute.'});return False
        if self.path.startswith('/api/') and not header and self.server.scheme=='https':
            self.response(401,{'error':'Session expirée. Rechargez la page pour vous reconnecter.'});return False
        self.send_response(401);self.headers_common();self.send_header('WWW-Authenticate','Basic realm="VTO Admin", charset="UTF-8"');self.send_header('Content-Length','0');self.end_headers();return False
    def do_GET(self):
        if not self.host_ok():return
        if self.server.scheme=='https' and (self.path=='/' or self.path.startswith('/?') or self.path=='/connexion') and self.browser():
            if not self.session():self.login_page();return
            if self.path=='/connexion':self.redirect('/');return
        if not self.authorized(): return
        try:
            if self.path=="/" or self.path.startswith("/?"): self.response(200,HTML,"text/html")
            elif self.path=="/demo-installation":self.response(200,demo_html(),"text/html")
            elif self.path=="/api/state":
                with LOCK: data=current()
                token=self.cookie() if self.session() else None
                entry=vto_session_info(token)
                if entry and data["ip"] and (entry["ip"]!=data["ip"] or (data["vto"]["fingerprint"] and entry["fingerprint"]!=data["vto"]["fingerprint"])):
                    with AUTH_LOCK:VTO_SESSIONS.pop(token,None)
                    entry=None
                data["vto_session"]=entry
                data["csrf"]=TOKEN;self.response(200,data)
            elif self.path=="/api/diagnostic-report":
                with LOCK: report=diagnostic_report(current())
                self.response(200,report,"text/plain")
            elif self.path=="/api/network/state":
                self.response(200,{"control":network_control(),"csrf":TOKEN})
            elif self.path=="/api/connectivity/state":
                target=setup_settings(config(CFG.read_text()))["ip"]
                CONNECTIVITY.request_target(target)
                self.response(200,{"connectivity":CONNECTIVITY.snapshot(target)})
            else: self.response(404,{"error":"Page inconnue."})
        except (ValueError,OSError,configparser.Error,subprocess.SubprocessError) as e:
            self.response(500,{"error":str(e) if isinstance(e,ValueError) else "Impossible de lire la configuration."})
    def do_POST(self):
        if not self.host_ok():return
        if self.path=='/connexion':self.form_login();return
        if self.path=='/deconnexion':
            if self.server.scheme!='https' or self.headers.get('Origin')!='https://'+self.headers.get('Host',''):
                self.response(403,'<!doctype html><html lang="fr"><meta charset="utf-8"><title>InterLink</title><p>Déconnexion refusée. <a href="/">Retour à InterLink</a></p></html>','text/html');return
            with AUTH_LOCK:
                SESSIONS.pop(self.cookie(),None)
                VTO_SESSIONS.pop(self.cookie(),None)
            self.redirect('/',self.cookie_header('',0));return
        if not self.authorized(): return
        host=self.headers.get("Host","")
        if self.headers.get("Origin")!=f"{self.server.scheme}://{host}" or not hmac.compare_digest(self.headers.get("X-CSRF-Token",""),TOKEN):
            self.response(403,{"error":"Requête refusée."});return
        try:
            length=int(self.headers.get("Content-Length","0"))
            limit=1500000 if self.path=="/api/update" else 65536
            if not 0<length<=limit: raise ValueError("Taille de requête incorrecte.")
            if self.headers.get("Content-Type")!="application/json": raise ValueError("Format de requête incorrect.")
            data=json.loads(self.rfile.read(length))
            VTO_CONTEXT.token=self.cookie() if self.session() else None
            VTO_CONTEXT.candidate=None
            with LOCK:
                if update_busy(): raise ValueError("Mise à jour web en cours. Attendez sa fin avant toute autre action.")
                if network_busy() and self.path!="/api/network":raise ValueError("Changement réseau en cours : confirmez ou annulez avant toute autre modification.")
                if self.path in ("/api/network","/api/setup/apply","/api/setup/finish","/api/apply","/api/vto/create","/api/vto/edit","/api/vto/remove","/api/restore","/api/import","/api/update","/api/restart","/api/reboot","/api/poweroff") and recovery_public():
                    raise ValueError("Reprise SIP en attente : finalise le logement avant de modifier la configuration ou redémarrer.")
                if self.path=="/api/network":result=queue_network(data,host,self.connection.getsockname()[0],self.server.scheme)
                elif self.path=="/api/setup/discover":result=vto_discover(data)
                elif self.path=="/api/setup/certificate":result=setup_certificate(data)
                elif self.path=="/api/setup/verify":result=setup_verify(data)
                elif self.path=="/api/setup/apply":result=setup_apply(data)
                elif self.path=="/api/setup/finish":result=setup_finish(data)
                elif self.path=="/api/setup/gate":result=setup_gate_change(data)
                elif self.path=="/api/recovery/scan":result=recovery_scan(data)
                elif self.path=="/api/recovery/apply":result=recovery_apply(data)
                elif self.path=="/api/recovery/batch":result=recovery_batch_apply(data)
                elif self.path=="/api/recovery/finish":result=recovery_finish(data)
                elif self.path=="/api/monitor": result={"monitor":MONITOR.set_auto(data)}
                elif self.path=="/api/connectivity":
                    target=setup_settings(config(CFG.read_text()))["ip"]
                    CONNECTIVITY.set_enabled(data)
                    result={"connectivity":CONNECTIVITY.snapshot(target)}
                elif self.path=="/api/cloud":
                    ip=extract(config(CFG.read_text()))["ip"]
                    trust=vto_trust(ip)
                    if not isinstance(data,dict):raise ValueError("Demande cloud invalide.")
                    if data.get("action")=="activate":result={"cloud":CLOUD.activate(data,ip,trust)}
                    elif data.get("action")=="deactivate" and data.get("confirm") is True:result={"cloud":CLOUD.deactivate(ip,trust)}
                    else:raise ValueError("Action cloud inconnue ou non confirmée.")
                elif self.path=="/api/apply": result=apply(data)
                elif self.path=="/api/vto/check": result=check_vto(data)
                elif self.path=="/api/vto/ring/read": result=vto_call_timing(data)
                elif self.path=="/api/vto/ring/set": result=vto_call_timing(data,write=True)
                elif self.path=="/api/vto/create": result=create_vto_room(data)
                elif self.path=="/api/vto/edit": result=change_vto_room(data)
                elif self.path=="/api/vto/remove": result=change_vto_room(data,remove=True)
                elif self.path=="/api/update": result=queue_update(data)
                elif self.path=="/api/restore": result=apply(restore=True)
                elif self.path=="/api/restart": restart_sip();result=current()
                elif self.path=="/api/name": set_name(data.get("name"));result=current()
                elif self.path=="/api/auto-backup":
                    result={"auto_backup":AUTO_BACKUP.change(data)}
                elif self.path=="/api/auto-backup/download":
                    result=AUTO_BACKUP.download(data)
                elif self.path=="/api/export":
                    result={"backup_file":encrypt_backup(backup_payload(CFG.read_text()),data.get("passphrase"))}
                elif self.path=="/api/import":
                    name,settings,auth=import_payload(decrypt_backup(data.get("backup_file"),data.get("passphrase")))
                    previous_name=BOX_INFO.read_text() if BOX_INFO.exists() else None
                    set_name(name)
                    try: result=apply(settings,imported=auth)
                    except Exception:
                        if previous_name is None: BOX_INFO.unlink(missing_ok=True)
                        else: atomic(BOX_INFO,previous_name)
                        raise
                elif self.path in ("/api/reboot","/api/poweroff"):
                    operation="reboot" if self.path=="/api/reboot" else "poweroff"
                    result=box_power(operation,data)
                else: self.response(404,{"error":"Action inconnue."});return
            vto_session_commit()
            result["vto_session"]=vto_session_info(VTO_CONTEXT.token)
            result["csrf"]=TOKEN;self.response(200,result)
        except (ValueError,RuntimeError) as e:
            if getattr(VTO_CONTEXT,"candidate",None):vto_session_invalidate()
            self.response(400,{"error":str(e),"vto_session":vto_session_info(getattr(VTO_CONTEXT,"token",None))})
        except Exception:
            if getattr(VTO_CONTEXT,"candidate",None):vto_session_invalidate()
            self.response(500,{"error":"Action impossible. Vérifiez le service via SSH."})
        finally:
            VTO_CONTEXT.token=None
            VTO_CONTEXT.candidate=None

class LocalServer(http.server.ThreadingHTTPServer):
    daemon_threads=True
    scheme="http"
    allowed_hosts=(f"127.0.0.1:{PORT}",f"localhost:{PORT}")

class LanServer(http.server.ThreadingHTTPServer):
    daemon_threads=True
    scheme="https"
    def __init__(self,interface,cert,key,hostname=None,legacy=False):
        self.network=interface.network
        def tls_context(certificate,private_key):
            context=ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
            context.minimum_version=ssl.TLSVersion.TLSv1_2
            context.load_cert_chain(str(certificate),str(private_key))
            return context
        self.context=tls_context(cert,key)
        if hostname:
            self.allowed_hosts=(f"{hostname}:{TLS_PORT}",)
            if legacy:
                # Preserve the already trusted certificate for the old IP.
                named_context=self.context
                self.context=tls_context(TLS_DIR/"server.crt",TLS_DIR/"server.key")
                def select_certificate(tls_socket,server_name,initial_context):
                    if server_name and server_name.lower()==hostname:
                        tls_socket.context=named_context
                    elif server_name and server_name!=str(interface.ip):
                        return ssl.ALERT_DESCRIPTION_UNRECOGNIZED_NAME
                self.context.sni_callback=select_certificate
                self.allowed_hosts+=(f"{interface.ip}:{TLS_PORT}",)
        else:
            self.allowed_hosts=(f"{interface.ip}:{TLS_PORT}",)
        super().__init__((str(interface.ip),TLS_PORT),Handler)
    def verify_request(self,request,address):
        # Do not accept administrative requests routed from another subnet.
        return ipaddress.IPv4Address(address[0]) in self.network
    def process_request_thread(self,request,address):
        try:
            request.settimeout(8)
            wrapped=self.context.wrap_socket(request,server_side=True)
        except (OSError,ssl.SSLError):
            self.shutdown_request(request);return
        super().process_request_thread(wrapped,address)

def lan_interface(value):
    interface=ipaddress.IPv4Interface(value)
    ip=interface.ip
    if not any(ip in r for r in (ipaddress.IPv4Network("10.0.0.0/8"),ipaddress.IPv4Network("172.16.0.0/12"),ipaddress.IPv4Network("192.168.0.0/16"))):
        raise ValueError("Adresse LAN RFC1918 privée requise.")
    if not 16<=interface.network.prefixlen<=30 or ip in (interface.network.network_address,interface.network.broadcast_address):
        raise ValueError("Masque ou adresse d'hôte incorrect (préfixe /16 à /30).")
    return interface

def discovery_hostname(value):
    if not isinstance(value,str) or not re.fullmatch(r"[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?\.local",value):
        raise ValueError("Nom réseau .local incorrect.")
    return value

def discovery_device(value):
    if not isinstance(value,str) or not re.fullmatch(r"[a-zA-Z0-9_][a-zA-Z0-9_.-]{0,14}",value) or value=="lo":
        raise ValueError("Interface réseau incorrecte.")
    return value

def discovery_plan():
    if not DISCOVERY_CONF.is_file() or not LAN_CONF.is_file():
        return None
    data=json.loads(DISCOVERY_CONF.read_text())
    return {"hostname":discovery_hostname(data["hostname"]),
            "device":discovery_device(data["device"]),
            "shared_tls":data.get("shared_tls") is True,
            "initial":str(lan_interface(json.loads(LAN_CONF.read_text())["interface"]))}

def discovery_address(plan):
    """Only addresses on the explicitly commissioned private IPv4 interface."""
    devices=ip_json("-4","addr","show","dev",plan["device"],"scope","global")
    choices=[]
    for dev in devices:
        if dev.get("ifname")!=plan["device"] or "UP" not in dev.get("flags",[]):
            continue
        for a in dev.get("addr_info",[]):
            if a.get("family")!="inet" or a.get("scope")!="global":
                continue
            try: choices.append(lan_interface(f"{a['local']}/{a['prefixlen']}"))
            except (ValueError,KeyError): pass
    initial=ipaddress.IPv4Interface(plan["initial"])
    return next((a for a in choices if a.ip==initial.ip),choices[0] if choices else None)

def discovery_worker(plan):
    """Bind the HTTPS socket only to the current address, never to 0.0.0.0."""
    while True:
        server=None
        try:
            address=discovery_address(plan)
            if not address:
                time.sleep(3)
                continue
            legacy=address.ip==ipaddress.IPv4Interface(plan["initial"]).ip
            named_tls=TLS_DIR if plan.get("shared_tls") else DISCOVERY_TLS
            server=LanServer(address,named_tls/"server.crt",named_tls/"server.key",
                             hostname=plan["hostname"],legacy=legacy)
            server.timeout=1
            print(f"InterLink HTTPS : {plan['hostname']}:{TLS_PORT} ({address})",flush=True)
            deadline=time.monotonic()+2
            while True:
                server.handle_request()
                if time.monotonic()>=deadline:
                    if discovery_address(plan)!=address:
                        break
                    deadline=time.monotonic()+2
        except (OSError,ValueError,KeyError):
            print("HTTPS par nom indisponible ; nouvel essai.",flush=True)
            time.sleep(3)
        finally:
            if server is not None: server.server_close()

def lan_worker():
    # Keep SSH fallback available even if DHCP hasn't brought up the address yet.
    while True:
        try:
            plan=discovery_plan()
            if plan:
                discovery_worker(plan)
                return
            cfg=json.loads(LAN_CONF.read_text())
            interface=lan_interface(cfg["interface"])
            server=LanServer(interface,str(TLS_DIR/"server.crt"),str(TLS_DIR/"server.key"))
            print(f"InterLink HTTPS : https://{interface.ip}:{TLS_PORT}",flush=True)
            server.serve_forever()
            server.server_close()
        except (OSError,ValueError,KeyError) as e:
            print("HTTPS LAN non disponible ; nouvel essai dans 15 secondes.",flush=True)
            time.sleep(15)

def vto_session_worker():
    while True:
        vto_session_info(None)
        time.sleep(30)

def serve():
    if os.getuid()==0: raise SystemExit("Le serveur ne doit pas tourner en root.")
    server=LocalServer(("127.0.0.1",PORT),Handler)
    MONITOR.load()
    AUTO_BACKUP.load()
    CONNECTIVITY.load()
    CLOUD.load()
    DIAG_HISTORY.load()
    threading.Thread(target=diagnostic_history_worker,daemon=True,name="diagnostic-history").start()
    threading.Thread(target=cloud_worker,daemon=True,name="cloud-monitor").start()
    threading.Thread(target=connectivity_worker,daemon=True,name="connectivity").start()
    threading.Thread(target=vto_session_worker,daemon=True,name="vto-session-cleanup").start()
    threading.Thread(target=monitor_worker,daemon=True,name="sip-monitor").start()
    if LAN_CONF.is_file(): threading.Thread(target=lan_worker,daemon=True).start()
    print(f"InterLink : écoute locale sur 127.0.0.1:{PORT}",flush=True)
    server.serve_forever()

UPDATER_CODE = r'''#!/usr/bin/python3
"""Root-owned narrow installer. Uploaded code runs only in the non-root web service."""
import base64, hashlib, hmac, http.client, json, os, stat, subprocess, tempfile, time
from pathlib import Path
ROOT=Path("/var/lib/vto-admin-update")
REQUEST=ROOT/"incoming"/"request.json"
STATUS=ROOT/"status.json"
AUTH=Path("/etc/vto-admin/update-auth.json")
ADMIN=Path("/etc/vto-admin/admin.json")
APP=Path("/opt/vto-admin/vto-admin.py")
BACKUP=ROOT/"previous.py"
SYSTEMCTL="/usr/bin/systemctl"
UNIT="vto-admin.service"
LIMIT=1048576

def atomic(path,data,mode=0o600,gid=0):
    fd,tmp=tempfile.mkstemp(prefix=".update-",dir=path.parent)
    try:
        with os.fdopen(fd,"wb") as f:
            f.write(data);f.flush();os.fsync(f.fileno())
            os.fchown(f.fileno(),0,gid);os.fchmod(f.fileno(),mode)
        os.replace(tmp,path)
        directory=os.open(path.parent,os.O_DIRECTORY)
        try: os.fsync(directory)
        finally: os.close(directory)
    finally:
        if os.path.exists(tmp): os.unlink(tmp)

def status(kind,message,gid):
    atomic(STATUS,json.dumps({"status":kind,"message":message},ensure_ascii=False).encode(),0o640,gid)

def service_ok():
    if subprocess.run([SYSTEMCTL,"is-active","--quiet",UNIT],timeout=5).returncode: return False
    c=http.client.HTTPConnection("127.0.0.1",8765,timeout=2)
    try:
        c.request("GET","/")
        r=c.getresponse()
        return r.status==401 and "VTO Admin" in r.getheader("WWW-Authenticate","")
    except (OSError,http.client.HTTPException): return False
    finally: c.close()

def restart_and_check():
    subprocess.run([SYSTEMCTL,"restart",UNIT],check=True,timeout=25)
    deadline=time.monotonic()+15
    while time.monotonic()<deadline:
        if service_ok():
            time.sleep(2)
            if service_ok(): return
        time.sleep(1)
    raise RuntimeError("Interface indisponible")

def run():
    auth=json.loads(AUTH.read_text())
    gid=int(auth["gid"]);uid=int(auth["uid"]);name=auth["user"]
    status("running","Vérification de la mise à jour…",gid)
    previous=None;changed=False
    try:
        user=subprocess.run([SYSTEMCTL,"show",UNIT,"--property=User","--value"],capture_output=True,text=True,check=True,timeout=5).stdout.strip()
        if uid==0 or not user or user!=name or APP.is_symlink() or APP.stat().st_uid!=0:
            raise RuntimeError("Service non conforme")
        # Le répertoire parent appartient à root. Refuser les liens et fichiers spéciaux.
        fd=os.open(REQUEST,os.O_RDONLY|os.O_NOFOLLOW|os.O_NONBLOCK)
        try:
            info=os.fstat(fd)
            if not stat.S_ISREG(info.st_mode) or info.st_uid!=uid or info.st_size>1500000:
                raise RuntimeError("Requête non valide")
            with os.fdopen(fd,"rb",closefd=False) as f: raw=f.read(1500001)
        finally:
            os.close(fd);REQUEST.unlink(missing_ok=True)
        if len(raw)>1500000:raise ValueError
        req=json.loads(raw)
        password=req.get("admin_password")
        credential=json.loads(ADMIN.read_text())
        if not isinstance(password,str) or not 1<=len(password)<=512:
            status("refused","Mot de passe administrateur InterLink manquant. Aucun fichier installé.",gid);return
        digest=hashlib.pbkdf2_hmac("sha256",password.encode(),bytes.fromhex(credential["salt"]),credential["rounds"]).hex()
        if not hmac.compare_digest(digest,credential["hash"]):
            status("refused","Mot de passe administrateur InterLink incorrect. Aucun fichier installé.",gid);return
        data=base64.b64decode(req["file"],validate=True)
        if not 0<len(data)<=LIMIT or not hmac.compare_digest(hashlib.sha256(data).hexdigest().upper(),req["sha256"]):
            status("refused","Empreinte invalide. Aucun fichier installé.",gid);return
        previous=APP.read_bytes()
        atomic(BACKUP,previous)
        status("running","Installation et contrôle de l'interface web…",gid)
        changed=True
        atomic(APP,data,0o644)
        restart_and_check()
        status("success","Mise à jour installée. Interface web vérifiée ; service SIP non redémarré.",gid)
    except Exception:
        if changed and previous is not None:
            try:
                atomic(APP,previous,0o644)
                restart_and_check()
                status("rollback","Mise à jour échouée : version précédente restaurée.",gid)
            except Exception:
                status("failed","Restauration à vérifier depuis SSH. Le service SIP n'a pas été redémarré par le module.",gid)
        else:
            status("refused","Mise à jour refusée ou fichier inaccessible. Aucun fichier installé.",gid)

if __name__=="__main__":
    if os.geteuid()!=0: raise SystemExit(1)
    run()
'''

NETWORK_HELPER_CODE = r'''#!/usr/bin/python3
"""Root-owned IPv4 DHCP/static transaction helper for simple ifupdown+dhcpcd installations."""
import base64, fcntl, hashlib, hmac, ipaddress, json, os, re, secrets, stat, subprocess, sys, tempfile, time
from pathlib import Path
ROOT=Path('/var/lib/rasip-network')
REQUEST=ROOT/'incoming'/'request.json'
PENDING=ROOT/'pending.json'
STATUS=ROOT/'status.json'
AUTH=Path('/etc/vto-admin/update-auth.json')
ADMIN=Path('/etc/vto-admin/admin.json')
DISCOVERY=Path('/etc/vto-admin/discovery.json')
CFG=Path('/etc/dhcpcd.conf')
INTERFACES=Path('/etc/network/interfaces')
INCLUDES=Path('/etc/network/interfaces.d')
RESOLV=Path('/etc/resolv.conf')
SYSCTL='/usr/bin/systemctl'
IP='/usr/sbin/ip'
TIMER='rasip-network-watch.timer'
BEGIN='# BEGIN RASIP IPv4'
END='# END RASIP IPv4'
WAIT=120
AVAHI='avahi-daemon.service'
AVAHI_SOCKET='avahi-daemon.socket'
AVAHI_RESOLVE='/usr/bin/avahi-resolve-host-name'

class Refused(Exception): pass

def run(*args,timeout=10):
    return subprocess.run(list(args),capture_output=True,text=True,check=True,timeout=timeout)

def active(unit):
    return subprocess.run([SYSCTL,'is-active','--quiet',unit],timeout=5).returncode==0

def atomic(path,data,mode=0o600,gid=0):
    fd,tmp=tempfile.mkstemp(prefix='.rasip-',dir=path.parent)
    try:
        with os.fdopen(fd,'wb') as f:
            f.write(data);f.flush();os.fsync(f.fileno());os.fchown(f.fileno(),0,gid);os.fchmod(f.fileno(),mode)
        os.replace(tmp,path)
        d=os.open(path.parent,os.O_DIRECTORY)
        try: os.fsync(d)
        finally: os.close(d)
    finally:
        if os.path.exists(tmp): os.unlink(tmp)

def write_json(path,obj,mode=0o600,gid=0):
    atomic(path,json.dumps(obj,ensure_ascii=False).encode(),mode,gid)

def status(kind,message,**extra):
    gid=int(json.loads(AUTH.read_text())['gid'])
    write_json(STATUS,dict(status=kind,message=message,**extra),0o640,gid)

def boot_id(): return Path('/proc/sys/kernel/random/boot_id').read_text().strip()

def private_interface(value):
    try: a=ipaddress.IPv4Interface(value)
    except (ValueError,TypeError): raise Refused('Adresse IPv4 ou masque invalide.') from None
    if not any(a.ip in ipaddress.IPv4Network(n) for n in ('10.0.0.0/8','172.16.0.0/12','192.168.0.0/16')) or not 16<=a.network.prefixlen<=30 or a.ip in (a.network.network_address,a.network.broadcast_address):
        raise Refused('Adresse IPv4 privée et masque /16 à /30 requis.')
    return a

def device_name(value):
    if not isinstance(value,str) or not re.fullmatch(r'[A-Za-z0-9_][A-Za-z0-9_.-]{0,14}',value) or value=='lo':raise Refused('Interface incorrecte.')
    return value

def settings(req):
    if req.get('mode')=='dhcp':return {'mode':'dhcp'}
    if req.get('mode')!='static':raise Refused('Mode IPv4 incorrect.')
    if not isinstance(req.get('ip'),str) or not isinstance(req.get('mask'),str):raise Refused('Adresse ou masque manquant.')
    a=private_interface(req['ip']+'/'+req['mask'])
    try: gw=ipaddress.IPv4Address(req.get('gateway'))
    except (ValueError,TypeError):raise Refused('Passerelle IPv4 incorrecte.') from None
    if gw not in a.network or gw in (a.ip,a.network.network_address,a.network.broadcast_address):raise Refused('La passerelle doit être un autre hôte du même sous-réseau.')
    dns=req.get('dns')
    if not isinstance(dns,list) or not 1<=len(dns)<=2:raise Refused('Renseigne un ou deux DNS IPv4.')
    try: servers=[ipaddress.IPv4Address(x) for x in dns if isinstance(x,str)]
    except (ValueError,TypeError):raise Refused('DNS IPv4 incorrect.') from None
    if len(servers)!=len(dns) or any(x.is_multicast or x.is_unspecified or x.is_loopback or x.is_link_local or x==ipaddress.IPv4Address('255.255.255.255') for x in servers):raise Refused('DNS IPv4 incorrect.')
    return {'mode':'static','cidr':str(a),'gateway':str(gw),'dns':list(dict.fromkeys(str(x) for x in servers))}

def safe_root_file(path,maxsize=131072):
    st=path.lstat()
    if not stat.S_ISREG(st.st_mode) or st.st_uid!=0 or st.st_mode&0o022 or st.st_size>maxsize:raise Refused('Fichier système personnalisé ou non conforme : '+str(path))
    return path.read_bytes(),stat.S_IMODE(st.st_mode),st.st_gid

def split_config(raw,device):
    try: text=raw.decode('utf-8')
    except UnicodeError:raise Refused('Configuration dhcpcd non reconnue.') from None
    count=(text.count(BEGIN),text.count(END));managed={'mode':'dhcp'}
    if count!=(0,0):
        if count!=(1,1):raise Refused('Bloc InterLink ambigu.')
        match=re.search(r'(?m)^'+re.escape(BEGIN)+r'\ninterface '+re.escape(device)+r'\nstatic ip_address=([^\n]+)\nstatic routers=([^\n]+)\nstatic domain_name_servers=([^\n]+)\n'+re.escape(END)+r'\n?\Z',text)
        if not match:raise Refused('Bloc InterLink modifié manuellement : intervention SSH requise.')
        a=private_interface(match.group(1));managed=settings({'mode':'static','ip':str(a.ip),'mask':str(a.netmask),'gateway':match.group(2),'dns':match.group(3).split()})
        text=text[:match.start()]
    for line in text.splitlines():
        tokens=line.split('#',1)[0].split()
        if tokens and tokens[0] in ('interface','profile','ssid','include','static','inform','inform6','fallback','noipv4','noipv4ll','nogateway','script','nohook','denyinterfaces','allowinterfaces'):
            # Refuse pre-existing per-interface profiles and custom DHCP/DNS hooks.
            if tokens[0]=='noipv4ll':continue
            raise Refused('Configuration dhcpcd personnalisée ('+tokens[0]+') : modification automatique refusée.')
    return text,managed

def proposed_config(raw,device,desired):
    text,old=split_config(raw,device)
    if desired['mode']=='static':
        if text and not text.endswith('\n'):text+='\n'
        text+=f'{BEGIN}\ninterface {device}\nstatic ip_address={desired["cidr"]}\nstatic routers={desired["gateway"]}\nstatic domain_name_servers={" ".join(desired["dns"])}\n{END}\n'
    return text.encode(),old

def dhcpcd_command():
    for binary in ('/usr/sbin/dhcpcd','/usr/bin/dhcpcd','/sbin/dhcpcd'):
        if Path(binary).is_file():return binary
    raise Refused('dhcpcd introuvable.')

def dhcp_process(device):
    cmd=dhcpcd_command();found=[]
    for flags in (['-4'],[]):
        try:
            pidpath=Path(run(cmd,*flags,'-P',device).stdout.strip())
            if not pidpath.is_absolute() or not str(pidpath).startswith(('/run/','/var/run/')):continue
            raw,_,_=safe_root_file(pidpath,128)
            pid=int(raw.strip());proc=Path('/proc')/str(pid)
            # The main dhcpcd process may drop privileges to _dhcpcd. Its root-owned
            # PID file and exact executable identify it without assuming UID 0.
            if pid<=1 or os.path.realpath(proc/'exe')!=os.path.realpath(cmd):continue
            binary=Path(os.path.realpath(cmd)).stat()
            if binary.st_uid!=0 or binary.st_mode&0o022:continue
            found.append((cmd,flags,pid))
        except (OSError,ValueError,Refused,subprocess.SubprocessError):continue
    if len(found)!=1:raise Refused('Processus dhcpcd IPv4 dédié non identifié. Aucun réglage appliqué.')
    return found[0]

def live(device):
    rows=json.loads(run(IP,'-j','-4','addr','show','dev',device,'scope','global').stdout)
    addresses=[]
    for row in rows:
        if row.get('ifname')!=device or 'UP' not in row.get('flags',[]):continue
        for x in row.get('addr_info',[]):
            try:
                iface=private_interface(f'{x["local"]}/{x["prefixlen"]}')
                addresses.append({'cidr':str(iface),'ip':str(iface.ip),'dynamic':x.get('dynamic') is True or (isinstance(x.get('valid_life_time'),int) and x['valid_life_time']<4294967295)})
            except (Refused,KeyError):continue
    routes=json.loads(run(IP,'-j','-4','route','show','default','dev',device).stdout)
    gateway=next((x.get('gateway') for x in sorted(routes,key=lambda x:x.get('metric',0)) if x.get('gateway')),None)
    dns=[parts[1] for l in RESOLV.read_text().splitlines() if len(parts:=l.split())>=2 and parts[0]=='nameserver']
    return {'addresses':addresses,'gateway':gateway,'dns':dns,'dhcp_route':any(x.get('protocol')=='dhcp' for x in routes)}

def verify_backend():
    plan=json.loads(DISCOVERY.read_text());device=device_name(plan['device'])
    hostname=plan.get('hostname','')
    if not re.fullmatch(r'[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?\.local',hostname):raise Refused('Nom réseau non activé.')
    if not active('networking.service') or any(active(x) for x in ('NetworkManager.service','systemd-networkd.service','dhcpcd.service')):raise Refused('Gestionnaire réseau différent : ifupdown seul est pris en charge.')
    if not active(AVAHI) or not Path(AVAHI_RESOLVE).is_file():raise Refused('Découverte Avahi inactive : aucun réglage réseau appliqué.')
    raw,_,_=safe_root_file(INTERFACES)
    lines=[x.split('#',1)[0].strip().split() for x in raw.decode().splitlines()];lines=[x for x in lines if x]
    allowed=[['source','/etc/network/interfaces.d/*'],['auto','lo'],['iface','lo','inet','loopback'],['allow-hotplug',device],['auto',device],['iface',device,'inet','dhcp'],['iface',device,'inet6','auto']]
    if any(x not in allowed for x in lines) or lines.count(['iface',device,'inet','dhcp'])!=1 or not any(x in (['auto',device],['allow-hotplug',device]) for x in lines):raise Refused('Configuration ifupdown non standard : modification refusée.')
    if INCLUDES.exists() and any(INCLUDES.iterdir()):raise Refused('Configuration réseau additionnelle détectée.')
    safe_root_file(RESOLV)
    raw,mode,gid=safe_root_file(CFG)
    _,old=split_config(raw,device)
    dhcp_process(device)
    state=live(device)
    if len(state['addresses'])!=1:raise Refused('Une seule adresse IPv4 privée sur cette interface est requise.')
    if not matches(state,old):raise Refused('Le mode IPv4 effectif ne correspond pas au profil dhcpcd. Aucun réglage appliqué.')
    if any(x.get('ifname')!=device and any(a.get('family')=='inet' and a.get('scope')=='global' for a in x.get('addr_info',[])) for x in json.loads(run(IP,'-j','-4','addr','show','scope','global').stdout)):raise Refused('Plusieurs interfaces IPv4 actives : modification refusée.')
    return device,hostname,raw,mode,gid,old,state

def matches(state,desired):
    if len(state['addresses'])!=1:return False
    a=state['addresses'][0]
    if desired['mode']=='static':return a['cidr']==desired['cidr'] and not a['dynamic'] and state['gateway']==desired['gateway'] and set(desired['dns']).issubset(state['dns'])
    return a['dynamic']

def wait_live(device,desired,seconds=40):
    end=time.monotonic()+seconds
    while time.monotonic()<end:
        try:
            state=live(device)
            if matches(state,desired):
                time.sleep(2)
                again=live(device)
                if matches(again,desired) and again['addresses'][0]['ip']==state['addresses'][0]['ip']:return again
        except (OSError,ValueError,Refused,subprocess.SubprocessError):pass
        time.sleep(2)
    raise Refused('Les paramètres réseau demandés ne sont pas constatés.')

def rebind(device):
    cmd,flags,pid=dhcp_process(device)
    run(cmd,*flags,'-n',device,timeout=15)

def withdraw_mdns():
    # Graceful shutdown while the previous address is still usable: peers can
    # receive the goodbye before dhcpcd removes the old IPv4 address.
    run(SYSCTL,'stop',AVAHI,AVAHI_SOCKET,timeout=12)
    time.sleep(2)

def announce_mdns(host,address=None):
    # Starting the service also starts its required socket. Leave it active
    # even if a link outage prevents a usable IPv4 address being verified.
    run(SYSCTL,'start',AVAHI,timeout=15)
    if address is None:return
    end=time.monotonic()+15
    while time.monotonic()<end:
        try:
            answer=run(AVAHI_RESOLVE,'-4',host,timeout=4).stdout.split()
            if len(answer)==2 and answer[0].rstrip('.').lower()==host and answer[1]==address:return
        except (OSError,subprocess.SubprocessError):pass
        time.sleep(1)
    raise Refused('Le nouveau nom mDNS ne correspond pas à l’adresse IPv4.')

def transaction_status(p,kind,message,state=None):
    extra={'id':p['id'],'mode':p['desired']['mode'],'desired':p['desired'],'address':p.get('address'),'configured':p['old']}
    if kind=='awaiting':extra['deadline']=time.time()+max(0,p['deadline']-time.monotonic())
    status(kind,message,**extra)

def rollback(p,reason):
    transaction_status(p,'rollingback',reason+' Restauration des paramètres précédents…')
    # The persistent snapshot is kept until the old configuration is live again.
    raw=base64.b64decode(p['original'],validate=True)
    old_live=None;needs_rebind=True
    try:
        if CFG.read_bytes()==raw:
            state=live(p['device'])
            if matches(state,p['old']):old_live=state;needs_rebind=False
    except (OSError,Refused,ValueError,subprocess.SubprocessError):
        pass
    if needs_rebind:
        try:withdraw_mdns()
        except (OSError,subprocess.SubprocessError):pass
        try:atomic(CFG,raw,p['file_mode'],p['file_gid'])
        except OSError:
            # Keep discovery reachable even when restoring the file requires a retry.
            try:announce_mdns(p['host'])
            except (OSError,Refused,ValueError,subprocess.SubprocessError):pass
            raise
        try:
            rebind(p['device']);old_live=wait_live(p['device'],p['old'],35)
        except (OSError,Refused,ValueError,subprocess.SubprocessError):
            try:
                # Fall back to the original commissioned system manager.
                run(SYSCTL,'--no-block','restart','networking.service',timeout=10)
                old_live=wait_live(p['device'],p['old'],55)
            except (OSError,Refused,ValueError,subprocess.SubprocessError):pass
    try:announce_mdns(p['host'],old_live['addresses'][0]['ip'] if old_live else None)
    except (OSError,Refused,ValueError,subprocess.SubprocessError):old_live=None
    if old_live is None:
        p['phase']='rollback';p['deadline']=time.monotonic()+30;write_json(PENDING,p)
        transaction_status(p,'rollingback','Fichier précédent restauré. Récupération réseau ou mDNS encore en cours ; nouvel essai automatique.')
        return
    PENDING.unlink(missing_ok=True)
    status('rollback',reason+' Paramètres précédents restaurés.',configured=p['old'])

def begin(req):
    if PENDING.exists(): raise Refused('Une modification réseau est déjà en cours.')
    if not active(TIMER):raise Refused('Surveillance de retour arrière inactive : aucun changement.')
    if active('vto-admin-update.service'):raise Refused('Mise à jour web en cours.')
    dev,host,raw,mode,gid,old,state=verify_backend()
    if req.get('local_ip')!=state['addresses'][0]['ip'] or req.get('host')!=host:raise Refused('Utilise le nom HTTPS du boîtier.')
    desired=settings(req)
    if desired['mode']=='static' and ipaddress.IPv4Interface(desired['cidr']).ip==ipaddress.IPv4Address(req.get('vto_ip')):raise Refused('L’adresse du VTO ne peut pas être celle du boîtier InterLink.')
    new,_=proposed_config(raw,dev,desired)
    if new==raw:status('ready','Ces réglages sont déjà configurés.',configured=old);return
    p={'id':secrets.token_hex(16),'device':dev,'host':host,'boot':boot_id(),'original':base64.b64encode(raw).decode(),'file_mode':mode,'file_gid':gid,'old':old,'desired':desired,'phase':'applying','deadline':time.monotonic()+95}
    write_json(PENDING,p)
    transaction_status(p,'applying','Application des nouveaux paramètres. La connexion peut être coupée.')
    try:
        withdraw_mdns()
        atomic(CFG,new,mode,gid)
        rebind(dev)
        result=wait_live(dev,desired)
        announce_mdns(host,result['addresses'][0]['ip'])
        p.update(phase='awaiting',deadline=time.monotonic()+WAIT,address=result['addresses'][0]['ip'])
        write_json(PENDING,p)
        transaction_status(p,'awaiting','Vérifie la connexion et confirme sous 120 secondes.')
    except (OSError,Refused,ValueError,subprocess.SubprocessError):
        rollback(p,'Les nouveaux paramètres n’ont pas pu être vérifiés.')

def consume():
    auth=json.loads(AUTH.read_text());uid=int(auth['uid'])
    if uid==0:raise Refused('Compte incorrect.')
    fd=os.open(REQUEST,os.O_RDONLY|os.O_NOFOLLOW|os.O_NONBLOCK)
    try:
        st=os.fstat(fd)
        if not stat.S_ISREG(st.st_mode) or st.st_uid!=uid or not 0<st.st_size<=8192:raise Refused('Requête invalide.')
        with os.fdopen(fd,'rb',closefd=False) as f:raw=f.read(8193)
    finally:
        os.close(fd);REQUEST.unlink(missing_ok=True)
    if len(raw)>8192:raise Refused('Requête invalide.')
    req=json.loads(raw);password=req.pop('admin_password',None)
    cred=json.loads(ADMIN.read_text())
    if not isinstance(password,str) or not 1<=len(password)<=512:raise Refused('Mot de passe administrateur requis.')
    digest=hashlib.pbkdf2_hmac('sha256',password.encode(),bytes.fromhex(cred['salt']),cred['rounds']).hex()
    if not hmac.compare_digest(digest,cred['hash']):raise Refused('Mot de passe InterLink incorrect.')
    return req

def action():
    req=consume();action=req.get('action')
    if action=='apply':begin(req);return
    if action not in ('confirm','cancel') or not PENDING.exists():raise Refused('Aucune opération réseau en attente.')
    p=json.loads(PENDING.read_text())
    if req.get('id')!=p['id']:raise Refused('Opération réseau différente.')
    if action=='cancel':rollback(p,'Annulation demandée.');return
    if p['phase']!='awaiting' or p['boot']!=boot_id() or time.monotonic()>=p['deadline']:raise Refused('Délai de confirmation expiré.')
    if req.get('host')!=p['host'] or req.get('local_ip')!=p['address']:raise Refused('Confirme depuis le nom HTTPS sur la nouvelle adresse IP.')
    state=live(p['device'])
    if not matches(state,p['desired']) or state['addresses'][0]['ip']!=p['address']:raise Refused('Connexion sur la nouvelle configuration non vérifiée.')
    PENDING.unlink()
    status('confirmed','Nouveaux paramètres réseau confirmés et conservés.',configured=p['desired'])

def watch():
    if not PENDING.exists():return
    p=json.loads(PENDING.read_text())
    if p['boot']!=boot_id() or time.monotonic()>=p['deadline']:
        rollback(p,'Confirmation absente ou redémarrage pendant le test.')

def main():
    if os.geteuid()!=0 or len(sys.argv)!=2:raise SystemExit(1)
    if sys.argv[1]=='probe':
        dev,host,raw,mode,gid,old,state=verify_backend();print(json.dumps({'device':dev,'hostname':host,'configured':old,'live':state}));return
    fd=os.open(ROOT/'lock',os.O_CREAT|os.O_RDWR|os.O_NOFOLLOW,0o600)
    try:
        fcntl.flock(fd,fcntl.LOCK_EX if sys.argv[1]=='action' else fcntl.LOCK_EX|fcntl.LOCK_NB)
    except BlockingIOError:
        # The independent timer retries when the running transaction releases the lock.
        os.close(fd);return
    try:
        if sys.argv[1]=='watch':watch()
        elif sys.argv[1]=='action':
            try:action()
            except Refused as e:
                if PENDING.exists():
                    p=json.loads(PENDING.read_text());transaction_status(p,'awaiting' if p['phase']=='awaiting' else 'rollingback' if p['phase']=='rollback' else 'applying',str(e))
                else:
                    try: configured=json.loads(STATUS.read_text()).get('configured',{'mode':'dhcp'})
                    except (OSError,ValueError):configured={'mode':'dhcp'}
                    status('refused',str(e),configured=configured)
            except Exception:
                if not PENDING.exists():
                    try: configured=json.loads(STATUS.read_text()).get('configured',{'mode':'dhcp'})
                    except (OSError,ValueError):configured={'mode':'dhcp'}
                    status('refused','Configuration non reconnue ou requête impossible. Aucun réglage appliqué.',configured=configured)
                else:raise
        else:raise SystemExit(1)
    finally:os.close(fd)

if __name__=='__main__':
    try:main()
    except Refused as e:raise SystemExit(str(e))
'''

ACCESS_RECOVERY_CODE = '#!/usr/bin/python3\n"""Physical InterLink password recovery. Invoked only by root at boot."""\nimport base64, hashlib, hmac, json, os, re, secrets, stat, subprocess, sys, tempfile\nfrom pathlib import Path\nBOOT=None\nSTATE=Path(\'/var/lib/interlink-access\')\nCRED=Path(\'/etc/vto-admin/admin.json\')\nFMT=\'INTERLINK-ACCESS-1\'\n\n# Shared check for local maintenance and isolated root helpers.\ndef card_recovery_path(model):\n    model=model.rstrip(b"\\0\\n")\n    if model==b"Radxa ROCK 4SE":\n        return Path("/mnt/interlink-recovery")\n    if model.startswith(b"Raspberry Pi "):\n        return Path("/boot/firmware")\n    return None\n\ndef card_mount_valid(path,mountinfo,metadata,is_mount,is_symlink=False):\n    if path not in (Path("/mnt/interlink-recovery"),Path("/boot/firmware")) or not is_mount or is_symlink:\n        return False\n    try:\n        entries={}\n        for line in mountinfo.splitlines():\n            before,after=line.split(" - ",1); a=before.split(); b=after.split()\n            if a[4] in ("/",str(path)):\n                if a[4] in entries:return False\n                entries[a[4]]=(a[3],set(a[5].split(",")),b[0],b[1],set(b[2].split(",")))\n        x,y=entries[str(path)],entries["/"]\n        p=re.fullmatch(r"/dev/(mmcblk[0-9]+)p[0-9]+",x[3])\n        q=re.fullmatch(r"/dev/(mmcblk[0-9]+)p[0-9]+",y[3])\n        if not (p and q and p[1]==q[1] and x[3]!=y[3] and x[0]==y[0]=="/" and x[2]=="vfat" and y[2]=="ext4" and "rw" in x[1] and "rw" in x[4] and metadata.st_uid==0 and stat.S_ISDIR(metadata.st_mode) and not metadata.st_mode&0o022):\n            return False\n        if path==Path("/mnt/interlink-recovery"):\n            # Dedicated FAT must never expose the recovery key to unprivileged Linux users.\n            if metadata.st_gid!=0 or metadata.st_mode&0o077 or not {"nodev","nosuid","noexec"}<=x[1]:\n                return False\n        return True\n    except (ValueError,KeyError,IndexError,TypeError):\n        return False\n\ndef recovery_card_mount():\n    try:\n        path=card_recovery_path(Path("/proc/device-tree/model").read_bytes())\n        if path is None:return None\n        return path if card_mount_valid(path,Path("/proc/self/mountinfo").read_text(),path.lstat(),path.is_mount(),path.is_symlink()) else None\n    except OSError:\n        return None\n\n\ndef compatible():\n    global BOOT\n    selected=recovery_card_mount()\n    if selected is None or (BOOT is not None and BOOT!=selected):return False\n    BOOT=selected\n    return True\n\ndef read(path,maximum,private=False):\n    with os.fdopen(os.open(path,os.O_RDONLY|os.O_NOFOLLOW|os.O_NONBLOCK),\'rb\') as f:\n        s=os.fstat(f.fileno())\n        if not stat.S_ISREG(s.st_mode) or s.st_nlink!=1 or not 1<=s.st_size<=maximum or s.st_uid!=0 or s.st_mode&0o022 or (private and s.st_mode&0o077): raise ValueError(\'Unsafe file\')\n        b=f.read(maximum+1)\n        if len(b)!=s.st_size: raise ValueError(\'Invalid size\')\n        return b\n\ndef sync_fat(directory):\n    subprocess.run(["/usr/bin/sync","-f","--",str(directory)],check=True,timeout=15,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)\n\ndef write(path,body,mode=0o600,gid=0,fat=False):\n    if isinstance(body,dict): body=json.dumps(body,separators=(\',\',\':\')).encode(\'ascii\')\n    fd,tmp=tempfile.mkstemp(prefix=\'.interlink-\',dir=path.parent)\n    try:\n        with os.fdopen(fd,\'wb\') as f:\n            if not fat: os.fchown(f.fileno(),0,gid); os.fchmod(f.fileno(),mode)\n            f.write(body); f.flush(); os.fsync(f.fileno())\n        if fat: sync_fat(path.parent)\n        os.replace(tmp,path)\n        d=os.open(path.parent,os.O_DIRECTORY|os.O_NOFOLLOW)\n        try: os.fsync(d)\n        finally: os.close(d)\n        if fat: sync_fat(path.parent)\n    finally:\n        if os.path.exists(tmp): os.unlink(tmp)\n\ndef publish_fat(path,body):\n    desired=json.dumps(body,separators=(\',\',\':\')).encode(\'ascii\')\n    try:\n        meta=path.lstat()\n    except FileNotFoundError:\n        pass\n    else:\n        if not stat.S_ISREG(meta.st_mode) or meta.st_uid!=0 or meta.st_mode&0o022 or meta.st_nlink!=1:\n            raise ValueError(\'Unsafe recovery file\')\n        if 1<=meta.st_size<=4096 and read(path,4096)==desired:\n            return False\n    write(path,desired,fat=True)\n    if read(path,4096)!=desired:raise OSError(\'Recovery write not confirmed\')\n    return True\n\ndef openssl(*args,data=None):\n    return subprocess.run([\'/usr/bin/openssl\',*map(str,args)],input=data,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,check=True,timeout=30).stdout\n\ndef safe_dir(path,private=False):\n    path.mkdir(mode=0o700,exist_ok=True)\n    s=path.lstat()\n    if not stat.S_ISDIR(s.st_mode) or s.st_uid!=0 or s.st_mode&0o022 or (private and s.st_mode&0o077): raise ValueError(\'Unsafe directory\')\n\ndef run(boot,state,cred):\n    # Parameters are private to the module; production entry point uses fixed paths.\n    safe_dir(state,True); directory=boot/\'interlink-access-recovery\'; safe_dir(directory)\n    key=state/\'private.pem\'; statefile=state/\'challenge.json\'; marker=directory/\'interlink-access.json\'; request=directory/\'request.json\'\n    if not key.exists():\n        if statefile.exists() or marker.exists() or request.exists(): raise ValueError(\'Existing recovery identity without key\')\n        write(key,openssl(\'genpkey\',\'-algorithm\',\'RSA\',\'-pkeyopt\',\'rsa_keygen_bits:3072\'))\n    read(key,8192,True)\n    modulus=openssl(\'rsa\',\'-in\',key,\'-modulus\',\'-noout\').decode().strip().split(\'=\',1)[1].lower()\n    if not re.fullmatch(\'[0-9a-f]{768}\',modulus): raise ValueError(\'Invalid key\')\n    if not statefile.exists(): write(statefile,{\'device\':secrets.token_hex(16),\'nonce\':secrets.token_hex(32)})\n    challenge=json.loads(read(statefile,1024,True))\n    if set(challenge)!={\'device\',\'nonce\'} or not re.fullmatch(\'[0-9a-f]{32}\',challenge[\'device\']) or not re.fullmatch(\'[0-9a-f]{64}\',challenge[\'nonce\']): raise ValueError(\'Invalid challenge\')\n    def publish(): publish_fat(marker,{\'format\':FMT,**challenge,\'modulus\':modulus})\n    status_path=directory/\'status.json\'\n    status=\'ready\'\n    if request.exists() or request.is_symlink():\n        try:\n            r=json.loads(read(request,4096))\n            if not isinstance(r,dict) or set(r)!={\'format\',\'device\',\'ciphertext\'} or r[\'format\']!=FMT or r[\'device\']!=challenge[\'device\']: raise ValueError(\'Invalid request\')\n            ciphertext=base64.b64decode(r[\'ciphertext\'],validate=True)\n            if len(ciphertext)!=384: raise ValueError(\'Invalid ciphertext\')\n            raw=openssl(\'pkeyutl\',\'-decrypt\',\'-inkey\',key,\'-pkeyopt\',\'rsa_padding_mode:oaep\',data=ciphertext)\n            if len(raw)<44 or len(raw)>288 or not hmac.compare_digest(raw[:32],bytes.fromhex(challenge[\'nonce\'])): raise ValueError(\'Invalid nonce\')\n            password=raw[32:].decode(\'utf-8\',\'strict\')\n            if not 12<=len(password)<=128 or \'\\x00\' in password: raise ValueError(\'Invalid password\')\n            old=json.loads(read(cred,4096)); meta=cred.stat()\n            if set(old)!={\'salt\',\'rounds\',\'hash\'} or meta.st_uid!=0 or stat.S_IMODE(meta.st_mode)!=0o640: raise ValueError(\'Invalid credentials\')\n            salt=secrets.token_bytes(24); rounds=400000\n            new={\'salt\':salt.hex(),\'rounds\':rounds,\'hash\':hashlib.pbkdf2_hmac(\'sha256\',password.encode(),salt,rounds).hex()}\n            # Consume before replacing credential: a power loss can require a new request,\n            # but a used request can never be accepted again.\n            challenge[\'nonce\']=secrets.token_hex(32); write(statefile,challenge); publish()\n            write(cred,new,0o640,meta.st_gid)\n            status=\'applied\'\n        except Exception:\n            status=\'rejected\'\n        # Never leave reusable requests on a normal card. No password in status/logs.\n        request.unlink(missing_ok=True)\n        sync_fat(directory)\n    else:\n        # Keep the last recovery result on normal boots; no gratuitous FAT rewrite.\n        try:\n            last=json.loads(read(status_path,1024))\n            if set(last)=={\'format\',\'status\'} and last[\'format\']==FMT and last[\'status\'] in (\'ready\',\'applied\',\'rejected\'):\n                status=last[\'status\']\n        except (FileNotFoundError,ValueError,TypeError):\n            pass\n    publish()\n    publish_fat(status_path,{\'format\':FMT,\'status\':status})\n    return status\n\nif __name__==\'__main__\':\n    if os.getuid()!=0 or len(sys.argv)!=1: sys.exit(1)\n    if not compatible(): sys.exit(0)\n    try: run(BOOT,STATE,CRED)\n    except Exception: sys.exit(1)\n'
RECOVERY_MIRROR_CODE = '#!/usr/bin/python3\n"""Root-owned, narrow copy of encrypted automatic InterLink snapshots.\nNever mounts, formats or edits boot files. Copies the per-card random key only\nwhen physical-card recovery has been explicitly authorized.\n"""\nimport base64, hashlib, hmac, json, os, pwd, re, stat, struct, subprocess, sys, tempfile, time\nfrom pathlib import Path\nBOOT=None\nSTATUS=Path("/run/rasip-recovery/card-mirror.json")\nSLOTS=("rasip-card-1.vto.json","rasip-card-2.vto.json")\nKEYFILE="rasip-card-key.json"\nFMT="RASIP-CARD-BACKUP-1"\n\n# Shared check for local maintenance and isolated root helpers.\ndef card_recovery_path(model):\n    model=model.rstrip(b"\\0\\n")\n    if model==b"Radxa ROCK 4SE":\n        return Path("/mnt/interlink-recovery")\n    if model.startswith(b"Raspberry Pi "):\n        return Path("/boot/firmware")\n    return None\n\ndef card_mount_valid(path,mountinfo,metadata,is_mount,is_symlink=False):\n    if path not in (Path("/mnt/interlink-recovery"),Path("/boot/firmware")) or not is_mount or is_symlink:\n        return False\n    try:\n        entries={}\n        for line in mountinfo.splitlines():\n            before,after=line.split(" - ",1); a=before.split(); b=after.split()\n            if a[4] in ("/",str(path)):\n                if a[4] in entries:return False\n                entries[a[4]]=(a[3],set(a[5].split(",")),b[0],b[1],set(b[2].split(",")))\n        x,y=entries[str(path)],entries["/"]\n        p=re.fullmatch(r"/dev/(mmcblk[0-9]+)p[0-9]+",x[3])\n        q=re.fullmatch(r"/dev/(mmcblk[0-9]+)p[0-9]+",y[3])\n        if not (p and q and p[1]==q[1] and x[3]!=y[3] and x[0]==y[0]=="/" and x[2]=="vfat" and y[2]=="ext4" and "rw" in x[1] and "rw" in x[4] and metadata.st_uid==0 and stat.S_ISDIR(metadata.st_mode) and not metadata.st_mode&0o022):\n            return False\n        if path==Path("/mnt/interlink-recovery"):\n            # Dedicated FAT must never expose the recovery key to unprivileged Linux users.\n            if metadata.st_gid!=0 or metadata.st_mode&0o077 or not {"nodev","nosuid","noexec"}<=x[1]:\n                return False\n        return True\n    except (ValueError,KeyError,IndexError,TypeError):\n        return False\n\ndef recovery_card_mount():\n    try:\n        path=card_recovery_path(Path("/proc/device-tree/model").read_bytes())\n        if path is None:return None\n        return path if card_mount_valid(path,Path("/proc/self/mountinfo").read_text(),path.lstat(),path.is_mount(),path.is_symlink()) else None\n    except OSError:\n        return None\n\n\ndef compatible():\n    global BOOT\n    selected=recovery_card_mount()\n    if selected is None or (BOOT is not None and BOOT!=selected):return False\n    BOOT=selected\n    return True\n\ndef bounded_fd(fd,maxsize,uid=None):\n    with os.fdopen(fd,"rb") as f:\n        s=os.fstat(f.fileno())\n        if not stat.S_ISREG(s.st_mode) or not 1<=s.st_size<=maxsize or s.st_nlink!=1:raise ValueError\n        if uid is not None and (s.st_uid!=uid or s.st_mode&0o077):raise ValueError\n        data=f.read(maxsize+1)\n        if len(data)!=s.st_size:raise ValueError\n        return data\n\ndef user_file(user,relative,limit):\n    # All directories opened by descriptor, no symlink traversal, no privileged\n    # read of files owned by another user. Source may change via atomic replacement.\n    path=Path(user.pw_dir)/".local/state/vto-admin"/relative\n    if not path.is_absolute():raise ValueError\n    fd=os.open("/",os.O_RDONLY|os.O_DIRECTORY)\n    try:\n        for part in path.parts[1:-1]:\n            if part in ("",".",".."):raise ValueError\n            nxt=os.open(part,os.O_RDONLY|os.O_DIRECTORY|os.O_NOFOLLOW,dir_fd=fd)\n            os.close(fd);fd=nxt\n            s=os.fstat(fd)\n            if s.st_uid not in (0,user.pw_uid) or s.st_mode&0o022:raise ValueError\n        return bounded_fd(os.open(path.name,os.O_RDONLY|os.O_NOFOLLOW|os.O_NONBLOCK,dir_fd=fd),limit,user.pw_uid)\n    finally:os.close(fd)\n\ndef envelope(raw,salt,keys):\n    e=json.loads(raw)\n    if not isinstance(e,dict) or set(e)!={"format","salt","iv","generation","created","ciphertext","hmac"} or e["format"]!=FMT:raise ValueError\n    s,iv,enc,tag=[base64.b64decode(e[k],validate=True) for k in ("salt","iv","ciphertext","hmac")]\n    g,t=e["generation"],e["created"]\n    if s!=salt or len(iv)!=16 or len(tag)!=32 or not 16<=len(enc)<=24000 or len(enc)%16 or type(g) is not int or not 1<=g<=2147483647 or type(t) is not int or not 0<=t<4102444800:raise ValueError\n    if not hmac.compare_digest(tag,hmac.new(keys[32:],b"RASIP-CARD-BACKUP-1\\0"+s+iv+struct.pack(">QQ",g,t)+enc,hashlib.sha256).digest()):raise ValueError\n    return e\n\ndef sync_fat(directory):\n    subprocess.run(["/usr/bin/sync","-f","--",str(directory)],check=True,timeout=15,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)\n\ndef durable_write(directory,name,data):\n    if not compatible():raise ValueError\n    fd,temp=tempfile.mkstemp(prefix=".rasip-copy-",dir=directory)\n    try:\n        with os.fdopen(fd,"wb") as w:w.write(data);w.flush();os.fsync(w.fileno())\n        if not compatible():raise ValueError\n        sync_fat(directory)\n        if not compatible():raise ValueError\n        os.replace(temp,directory/name)\n        d=os.open(directory,os.O_DIRECTORY|os.O_NOFOLLOW)\n        try:os.fsync(d)\n        finally:os.close(d)\n        sync_fat(directory)\n    finally:\n        if os.path.exists(temp):os.unlink(temp)\n\ndef report(state,generation=None):\n    body={"state":state,"time":int(time.time())}\n    if generation is not None:body["generation"]=generation\n    fd,temp=tempfile.mkstemp(prefix=".status-",dir=STATUS.parent)\n    try:\n        with os.fdopen(fd,"w") as w:json.dump(body,w);w.flush();os.fchmod(w.fileno(),0o644)\n        os.replace(temp,STATUS)\n    finally:\n        if os.path.exists(temp):os.unlink(temp)\n\ndef main():\n    if os.getuid()!=0 or len(sys.argv)!=2 or not re.fullmatch(r"[a-z_][a-z0-9_-]*",sys.argv[1]):raise SystemExit(1)\n    if not compatible():report("unavailable");return\n    user=pwd.getpwnam(sys.argv[1])\n    if user.pw_uid==0:raise ValueError\n    try:profile=json.loads(user_file(user,"rasip-card-recovery/profile.json",2048))\n    except FileNotFoundError:report("waiting");return\n    if not isinstance(profile,dict) or set(profile)!={"format","salt","keys","enabled","mirror_authorized"} or profile["format"]!=FMT or type(profile["enabled"]) is not bool or type(profile["mirror_authorized"]) is not bool:raise ValueError\n    if not profile["enabled"] or not profile["mirror_authorized"]:report("paused");return\n    salt,keys=[base64.b64decode(profile[k],validate=True) for k in ("salt","keys")]\n    if len(salt)!=32 or len(keys)!=64:raise ValueError\n    sources={}\n    for slot in SLOTS:\n        try:raw=user_file(user,"rasip-card-recovery/"+slot,40000)\n        except FileNotFoundError:continue\n        sources[slot]=(envelope(raw,salt,keys),raw)\n    if not sources:report("waiting");return\n    if len(sources)==2 and len({v[0]["generation"] for v in sources.values()})!=2:raise ValueError\n    directory=BOOT/"rasip-card-recovery"\n    if not compatible() or os.statvfs(BOOT).f_bavail*os.statvfs(BOOT).f_frsize<1048576:raise ValueError\n    directory.mkdir(exist_ok=True)\n    if not stat.S_ISDIR(directory.lstat().st_mode):raise ValueError\n    # Validate all present files before touching either destination. A card with\n    # a different key or corrupt file is not silently overwritten.\n    existing={}\n    for slot in SLOTS:\n        try:raw=bounded_fd(os.open(directory/slot,os.O_RDONLY|os.O_NOFOLLOW|os.O_NONBLOCK),40000)\n        except FileNotFoundError:continue\n        existing[slot]=(envelope(raw,salt,keys),raw)\n    # Do not publish a key over an existing different key or orphaned slots.\n    expected={"format":"RASIP-CARD-KEY-1","salt":profile["salt"],"keys":profile["keys"]}\n    try:old_key=json.loads(bounded_fd(os.open(directory/KEYFILE,os.O_RDONLY|os.O_NOFOLLOW|os.O_NONBLOCK),2048))\n    except FileNotFoundError:\n        if existing:raise ValueError\n        old_key=None\n    if old_key is not None and old_key!=expected:raise ValueError\n    for slot,(old,raw) in existing.items():\n        if slot not in sources or old["generation"]>sources[slot][0]["generation"] or (old["generation"]==sources[slot][0]["generation"] and raw!=sources[slot][1]):raise ValueError\n    if old_key is None:\n        durable_write(directory,KEYFILE,json.dumps(expected,separators=(",",":")).encode())\n        if json.loads(bounded_fd(os.open(directory/KEYFILE,os.O_RDONLY|os.O_NOFOLLOW|os.O_NONBLOCK),2048))!=expected:raise ValueError\n    for slot,(e,raw) in sorted(sources.items(),key=lambda x:x[1][0]["generation"]):\n        if slot in existing and existing[slot][1]==raw:continue\n        durable_write(directory,slot,raw)\n        # Re-read ciphertext and authenticate after copy.\n        copied=bounded_fd(os.open(directory/slot,os.O_RDONLY|os.O_NOFOLLOW|os.O_NONBLOCK),40000)\n        if copied!=raw or envelope(copied,salt,keys)!=e:raise ValueError\n    report("synced",max(e["generation"] for e,_ in sources.values()))\n\nif __name__=="__main__":\n    try:main()\n    except Exception:\n        try:report("error")\n        except Exception:pass\n        sys.exit(1)\n'
RECOVERY_MIRROR_HELPER=Path("/usr/local/sbin/rasip-recovery-mirror.py")
RECOVERY_MIRROR_SERVICE="rasip-recovery-mirror.service"
RECOVERY_MIRROR_TIMER="rasip-recovery-mirror.timer"

# Shared check for local maintenance and isolated root helpers.
def card_recovery_path(model):
    model=model.rstrip(b"\0\n")
    if model==b"Radxa ROCK 4SE":
        return Path("/mnt/interlink-recovery")
    if model.startswith(b"Raspberry Pi "):
        return Path("/boot/firmware")
    return None

def card_mount_valid(path,mountinfo,metadata,is_mount,is_symlink=False):
    if path not in (Path("/mnt/interlink-recovery"),Path("/boot/firmware")) or not is_mount or is_symlink:
        return False
    try:
        entries={}
        for line in mountinfo.splitlines():
            before,after=line.split(" - ",1); a=before.split(); b=after.split()
            if a[4] in ("/",str(path)):
                if a[4] in entries:return False
                entries[a[4]]=(a[3],set(a[5].split(",")),b[0],b[1],set(b[2].split(",")))
        x,y=entries[str(path)],entries["/"]
        p=re.fullmatch(r"/dev/(mmcblk[0-9]+)p[0-9]+",x[3])
        q=re.fullmatch(r"/dev/(mmcblk[0-9]+)p[0-9]+",y[3])
        if not (p and q and p[1]==q[1] and x[3]!=y[3] and x[0]==y[0]=="/" and x[2]=="vfat" and y[2]=="ext4" and "rw" in x[1] and "rw" in x[4] and metadata.st_uid==0 and stat.S_ISDIR(metadata.st_mode) and not metadata.st_mode&0o022):
            return False
        if path==Path("/mnt/interlink-recovery"):
            # Dedicated FAT must never expose the recovery key to unprivileged Linux users.
            if metadata.st_gid!=0 or metadata.st_mode&0o077 or not {"nodev","nosuid","noexec"}<=x[1]:
                return False
        return True
    except (ValueError,KeyError,IndexError,TypeError):
        return False

def recovery_card_mount():
    try:
        path=card_recovery_path(Path("/proc/device-tree/model").read_bytes())
        if path is None:return None
        return path if card_mount_valid(path,Path("/proc/self/mountinfo").read_text(),path.lstat(),path.is_mount(),path.is_symlink()) else None
    except OSError:
        return None


def setup_access_recovery():
    if os.getuid()!=0:return False
    mount=recovery_card_mount()
    if mount is None:return False
    helper=Path('/usr/local/sbin/interlink-access-recovery.py')
    atomic(helper,ACCESS_RECOVERY_CODE);os.chown(helper,0,0);os.chmod(helper,0o700)
    service=Path('/etc/systemd/system/interlink-access-recovery.service')
    atomic(service,f"""[Unit]
Description=InterLink - récupération physique au démarrage
After=local-fs.target
Before=vto-admin.service
RequiresMountsFor={mount}
ConditionPathIsMountPoint={mount}
[Service]
Type=oneshot
User=root
ExecStart=/usr/bin/python3 -I /usr/local/sbin/interlink-access-recovery.py
RemainAfterExit=yes
TimeoutStartSec=120
UMask=0077
NoNewPrivileges=true
PrivateTmp=true
ProtectHome=true
[Install]
WantedBy=multi-user.target
""")
    os.chown(service,0,0);os.chmod(service,0o644)
    subprocess.run([SYSCTL,'daemon-reload'],check=True,timeout=20)
    # Never execute at install or upgrade time: only the next boot.
    subprocess.run([SYSCTL,'enable','interlink-access-recovery.service'],check=True,timeout=20)
    return True

def access_recovery_enable():
    if os.getuid()!=0 or not os.environ.get('SUDO_USER') or os.environ['SUDO_USER']=='root':raise SystemExit('Commande réservée à la maintenance Linux autorisée.')
    if not setup_access_recovery():raise SystemExit('Partition de secours microSD compatible non détectée. Aucune modification.')
    print('Module installé. La carte sera initialisée au prochain démarrage, sans modifier le mot de passe.')

def setup_recovery_mirror(name):
    if os.getuid()!=0 or not re.fullmatch(r"[a-z_][a-z0-9_-]*",name) or pwd.getpwnam(name).pw_uid==0:raise ValueError("Compte de maintenance invalide.")
    mount=recovery_card_mount()
    if mount is None:return False
    # The helper independently verifies the same physical microSD root+boot
    # mount and does not modify any boot file. No sudo access from the web.
    atomic(RECOVERY_MIRROR_HELPER,RECOVERY_MIRROR_CODE)
    os.chown(RECOVERY_MIRROR_HELPER,0,0);os.chmod(RECOVERY_MIRROR_HELPER,0o700)
    service=f"""[Unit]
Description=RaSIP - copie chiffrée vers la microSD
After=local-fs.target
[Service]
Type=oneshot
User=root
ExecStart=/usr/bin/python3 -I {RECOVERY_MIRROR_HELPER} {name}
TimeoutStartSec=60
UMask=0077
RuntimeDirectory=rasip-recovery
RuntimeDirectoryMode=0755
RuntimeDirectoryPreserve=yes
ProtectSystem=strict
ProtectHome=read-only
ReadWritePaths={mount} /run/rasip-recovery
NoNewPrivileges=true
PrivateTmp=true
"""
    timer="""[Unit]
Description=RaSIP - copie périodique de la sauvegarde chiffrée
[Timer]
OnBootSec=90s
OnUnitActiveSec=60s
AccuracySec=5s
[Install]
WantedBy=timers.target
"""
    for filename,content in ((RECOVERY_MIRROR_SERVICE,service),(RECOVERY_MIRROR_TIMER,timer)):
        dest=Path("/etc/systemd/system")/filename
        atomic(dest,content);os.chown(dest,0,0);os.chmod(dest,0o644)
    subprocess.run([SYSCTL,"daemon-reload"],check=True,timeout=20)
    subprocess.run([SYSCTL,"enable","--now",RECOVERY_MIRROR_TIMER],check=True,timeout=20)
    return True

def recovery_mirror_enable():
    name=os.environ.get("SUDO_USER","")
    if os.getuid()!=0 or not name or name=="root":raise SystemExit("Lancer avec sudo depuis le compte InterLink.")
    actual=subprocess.run([SYSCTL,"show",WEB_UNIT,"--property=User","--value"],capture_output=True,text=True,check=True,timeout=10).stdout.strip()
    if name!=actual:raise SystemExit("Compte InterLink non confirmé. Aucune modification.")
    if not setup_recovery_mirror(name):raise SystemExit("Partition de secours microSD compatible non détectée. Aucun module installé.")
    print("Module de copie microSD installé. Le service SIP n’a pas été redémarré.")

def secure_root_dir(path,mode,gid):
    if path.is_symlink() or (path.exists() and (not path.is_dir() or path.stat().st_uid!=0)):
        raise RuntimeError("Répertoire de mise à jour non conforme.")
    path.mkdir(mode=mode,parents=True,exist_ok=True)
    os.chown(path,0,gid);os.chmod(path,mode)

def setup_updater(name):
    u=pwd.getpwnam(name)
    if u.pw_uid==0: raise RuntimeError("Compte de maintenance incorrect.")
    secure_root_dir(UPDATE_ROOT,0o750,u.pw_gid)
    secure_root_dir(UPDATE_ROOT/"incoming",0o770,u.pw_gid)
    if UPDATE_AUTH.exists():
        stored=json.loads(UPDATE_AUTH.read_text())
        if stored.get("uid")!=u.pw_uid or stored.get("gid")!=u.pw_gid or stored.get("user")!=name:
            raise RuntimeError("Compte du module de mise à jour différent.")
    # L'ancien hash de clé de maintenance est supprimé ; l'administrateur web s'authentifie à nouveau.
    atomic(UPDATE_AUTH,json.dumps({"uid":u.pw_uid,"gid":u.pw_gid,"user":name}))
    os.chown(UPDATE_AUTH,0,0);os.chmod(UPDATE_AUTH,0o600)
    atomic(UPDATE_HELPER,UPDATER_CODE);os.chown(UPDATE_HELPER,0,0);os.chmod(UPDATE_HELPER,0o700)
    unit=Path("/etc/systemd/system")/UPDATE_UNIT
    atomic(unit,f"[Unit]\nDescription=VTO Admin - installation contrôlée des mises à jour web\n\n[Service]\nType=oneshot\nUser=root\nExecStart=/usr/bin/python3 -I {UPDATE_HELPER}\nTimeoutStartSec=90\nUMask=0077\n")
    os.chown(unit,0,0);os.chmod(unit,0o644)
    atomic(UPDATE_STATUS,json.dumps({"status":"ready","message":"Module de mise à jour prêt. Utilise ton mot de passe administrateur InterLink."}))
    os.chown(UPDATE_STATUS,0,u.pw_gid);os.chmod(UPDATE_STATUS,0o640)

def write_sudoers(name):
    if not re.fullmatch(r"[a-z_][a-z0-9_-]*",name): raise ValueError("Compte Linux non pris en charge.")
    rule=f"{name} ALL=(root) NOPASSWD: {SYSCTL} stop {UNIT}, {SYSCTL} start {UNIT}, {SYSCTL} restart {UNIT}, {SYSCTL} reboot, {SYSCTL} poweroff, {SYSCTL} --no-block start {UPDATE_UNIT}\n"
    fd,tmp=tempfile.mkstemp(prefix="vto-sudoers-")
    try:
        with os.fdopen(fd,"w") as f:f.write(rule)
        os.chmod(tmp,0o440)
        subprocess.run(["/usr/sbin/visudo","-cf",tmp],check=True)
        atomic(SUDOERS,rule);os.chmod(SUDOERS,0o440)
    finally: os.unlink(tmp)

def install_stop_settings():
    if STOP_DROP.exists() and STOP_DROP.read_text().strip()!=STOP_SETTINGS.strip():
        raise ValueError("La règle d'arrêt SIP a déjà été personnalisée : vérifier 30-stop.conf avant la mise à jour.")
    atomic(STOP_DROP,STOP_SETTINGS)
    os.chmod(STOP_DROP,0o644)

def read_install_password():
    """Repeat an invalid first-install password instead of aborting setup."""
    while True:
        operator=getpass.getpass("Choisis un mot de passe admin (12 caractères minimum) : ")
        if not 12<=len(operator)<=128:
            print("Mot de passe invalide : entre 12 et 128 caractères. Réessaie.",flush=True)
            continue
        if operator!=getpass.getpass("Confirme le mot de passe : "):
            print("Les mots de passe ne correspondent pas. Réessaie.",flush=True)
            continue
        return operator

def install():
    if os.geteuid()!=0 or not os.environ.get("SUDO_USER") or os.environ["SUDO_USER"]=="root":
        raise SystemExit("Lancer avec sudo depuis le compte Linux utilisé par Linphone.")
    name=os.environ["SUDO_USER"]; u=pwd.getpwnam(name)
    if not re.fullmatch(r"[a-z_][a-z0-9_-]*",name): raise SystemExit("Compte Linux non pris en charge.")
    home=Path(u.pw_dir); path=home/".linphonerc"
    if not path.is_file() or path.stat().st_uid!=u.pw_uid: raise SystemExit("Configuration Linphone introuvable pour cet utilisateur.")
    setup_settings(config(path.read_text()))
    sr=subprocess.run([SYSCTL,"show",UNIT,"--property=User","--value"],capture_output=True,text=True,check=True)
    if sr.stdout.strip()!=name: raise SystemExit("Le service SIP ne correspond pas à cet utilisateur. Rien n'a été changé.")
    if STOP_DROP.exists() and STOP_DROP.read_text().strip()!=STOP_SETTINGS.strip():
        raise SystemExit("La règle d'arrêt SIP a déjà été personnalisée : installation annulée.")
    operator=read_install_password()
    salt=secrets.token_bytes(24); rounds=400000
    cred={"salt":salt.hex(),"rounds":rounds,"hash":hashlib.pbkdf2_hmac("sha256",operator.encode(),salt,rounds).hex()}
    APP.parent.mkdir(mode=0o755,exist_ok=True)
    if Path(__file__).resolve()!=APP.resolve(): shutil.copyfile(__file__,APP)
    os.chmod(APP,0o644);os.chown(APP,0,0)
    CREDENTIALS.parent.mkdir(mode=0o750,exist_ok=True);os.chown(CREDENTIALS.parent,0,u.pw_gid);os.chmod(CREDENTIALS.parent,0o750)
    atomic(CREDENTIALS,json.dumps(cred));os.chown(CREDENTIALS,0,u.pw_gid);os.chmod(CREDENTIALS,0o640)
    setup_updater(name)
    setup_tls_helper()
    write_sudoers(name)
    unit=f"""[Unit]
Description=VTO Admin local
After=network.target

[Service]
Type=simple
User={name}
Environment=HOME={home}
ExecStart=/usr/bin/python3 {APP} serve
Restart=on-failure
RestartSec=3
PrivateTmp=false
UMask=0077

[Install]
WantedBy=multi-user.target
"""
    dest=Path("/etc/systemd/system")/WEB_UNIT
    atomic(dest,unit);os.chmod(dest,0o644)
    install_stop_settings()
    subprocess.run([SYSCTL,"daemon-reload"],check=True)
    subprocess.run([SYSCTL,"enable","--now",WEB_UNIT],check=True)
    try:
        if setup_recovery_mirror(name):print("Module de copie microSD installé ; activation des sauvegardes depuis l’interface.")
    except Exception:print("Module de copie microSD non confirmé ; le service SIP reste indépendant.")
    try:
        if setup_access_recovery():print("Récupération physique activée au prochain démarrage.")
    except Exception:print("Module de récupération physique non installé ; aucun changement des identifiants.")
    print("\nInterLink installé. Arrêt SIP sécurisé configuré ; Linphone n'a pas été redémarré.")
    print("Ouvre un tunnel SSH depuis ton ordinateur puis http://127.0.0.1:8765 (admin).")

def upgrade():
    if os.geteuid()!=0 or not os.environ.get("SUDO_USER") or os.environ["SUDO_USER"]=="root":
        raise SystemExit("Lancer avec sudo depuis le compte administrateur du Raspberry.")
    name=os.environ["SUDO_USER"]
    if not APP.is_file() or not CREDENTIALS.is_file():
        raise SystemExit("InterLink n'est pas installé. Utiliser install.")
    user=subprocess.run([SYSCTL,"show",WEB_UNIT,"--property=User","--value"],
                        capture_output=True,text=True,check=True).stdout.strip()
    if name!=user: raise SystemExit("Utilisateur du service différent : mise à jour annulée.")
    sip_user=subprocess.run([SYSCTL,"show",UNIT,"--property=User","--value"],
                           capture_output=True,text=True,check=True).stdout.strip()
    if name!=sip_user: raise SystemExit("Utilisateur SIP différent : mise à jour annulée.")
    if STOP_DROP.exists() and STOP_DROP.read_text().strip()!=STOP_SETTINGS.strip():
        raise SystemExit("La règle d'arrêt SIP a déjà été personnalisée : mise à jour annulée.")
    update_unit_path=Path("/etc/systemd/system")/UPDATE_UNIT
    if update_unit_path.exists():
        update_active=subprocess.run([SYSCTL,"show",UPDATE_UNIT,"--property=ActiveState","--value"],
                                     capture_output=True,text=True,check=True,timeout=8).stdout.strip()
        if update_active not in ("inactive","failed") or UPDATE_REQUEST.exists():
            raise SystemExit("Une mise à jour web est déjà en cours ou en attente.")
    drop=Path("/etc/systemd/system/vto-admin.service.d/20-sip-status.conf")
    prior=APP.read_text()
    old_drop=drop.read_text() if drop.exists() else None
    old_stop=STOP_DROP.read_text() if STOP_DROP.exists() else None
    updated=Path(__file__).read_text()
    old_sudo=SUDOERS.read_text() if SUDOERS.exists() else None
    # La migration du module d'installation est elle aussi réversible.
    updater_snapshots={}
    for path in (UPDATE_AUTH,UPDATE_HELPER,update_unit_path,UPDATE_STATUS):
        if path.is_file():
            info=path.stat()
            updater_snapshots[path]=(path.read_text(),info.st_uid,info.st_gid,info.st_mode&0o777)
        else: updater_snapshots[path]=None
    try:
        setup_updater(name)
        write_sudoers(name)
        atomic(APP,updated);os.chmod(APP,0o644)
        atomic(drop,"[Service]\nPrivateTmp=false\n");os.chmod(drop,0o644)
        install_stop_settings()
        subprocess.run([SYSCTL,"daemon-reload"],check=True)
        subprocess.run([SYSCTL,"restart",WEB_UNIT],check=True)
        time.sleep(2)
        subprocess.run([SYSCTL,"is-active","--quiet",WEB_UNIT],check=True)
    except Exception:
        atomic(APP,prior);os.chmod(APP,0o644)
        if old_sudo is None: SUDOERS.unlink(missing_ok=True)
        else: atomic(SUDOERS,old_sudo);os.chmod(SUDOERS,0o440)
        if old_drop is None: drop.unlink(missing_ok=True)
        else: atomic(drop,old_drop);os.chmod(drop,0o644)
        if old_stop is None: STOP_DROP.unlink(missing_ok=True)
        else: atomic(STOP_DROP,old_stop);os.chmod(STOP_DROP,0o644)
        for path,prior_file in updater_snapshots.items():
            if prior_file is None: path.unlink(missing_ok=True)
            else:
                body,uid,gid,mode=prior_file
                atomic(path,body);os.chown(path,uid,gid);os.chmod(path,mode)
        subprocess.run([SYSCTL,"daemon-reload"],check=True)
        subprocess.run([SYSCTL,"restart",WEB_UNIT],check=True)
        raise SystemExit("Échec de mise à jour : version précédente restaurée.")
    print(f"InterLink {APP_VERSION} mis à jour. Identifiants préservés. Linphone non redémarré.")
    print("Les mises à jour web utilisent désormais le mot de passe administrateur InterLink, sans clé de maintenance.")

TLS_HELPER_SOURCE = '#!/usr/bin/python3\n"""InterLink TLS v1. Root-only signing service; no SIP or VTO operations."""\nimport argparse, ctypes, datetime, fcntl, hashlib, http.client, ipaddress, json\nimport os, re, secrets, shutil, socket, ssl, stat, subprocess, tempfile, time\nfrom pathlib import Path\nOPENSSL="/usr/bin/openssl"\nSYS="/usr/bin/systemctl"\nBASE=Path("/etc/vto-admin")\nSERVICE="vto-admin.service"\nHELPER=Path("/usr/local/sbin/interlink-tls.py")\nUNITS=Path("/etc/systemd/system")\nRFC1918=tuple(ipaddress.IPv4Network(x) for x in ("10.0.0.0/8","172.16.0.0/12","192.168.0.0/16"))\nFILES=("ca.pem","ca.cer","server.crt","server.key","leaf.pem","intermediate.pem")\nFORMAT="INTERLINK-TLS-1"\nROOT_DAYS=7305\nINTERMEDIATE_DAYS=7300\nLEAF_DAYS=365\nRENEW_DAYS=180\nTIMED_SERVICE="""[Unit]\nDescription=InterLink - renouvellement HTTPS local\nAfter=network.target\n[Service]\nType=oneshot\nUser=root\nUMask=0077\nExecStart=/usr/bin/python3 -I /usr/local/sbin/interlink-tls.py renew\nTimeoutStartSec=180\nNoNewPrivileges=true\nPrivateTmp=true\nProtectHome=true\nProtectSystem=strict\nReadWritePaths=/etc/vto-admin\n"""\nTIMED_TIMER="""[Unit]\nDescription=InterLink - contrôle automatique du certificat HTTPS\n[Timer]\nOnBootSec=45s\nOnUnitInactiveSec=30min\nAccuracySec=30s\n[Install]\nWantedBy=timers.target\n"""\ndef run(*a,check=True,timeout=60):\n    return subprocess.run(list(map(str,a)),check=check,capture_output=True,timeout=timeout,stdin=subprocess.DEVNULL,\n                          env={"PATH":"/usr/sbin:/usr/bin:/sbin:/bin","LC_ALL":"C","HOME":"/root"})\ndef openssl(*a,check=True):\n    return run(OPENSSL,*a,check=check)\ndef need(ok,message):\n    if not ok: raise RuntimeError(message)\ndef sync_dir(p):\n    fd=os.open(p,os.O_RDONLY|os.O_DIRECTORY|os.O_NOFOLLOW)\n    try:os.fsync(fd)\n    finally:os.close(fd)\ndef sync_files(p):\n    for f in p.iterdir():\n        if f.is_dir(): sync_files(f)\n        else:\n            fd=os.open(f,os.O_RDONLY|os.O_NOFOLLOW)\n            try:os.fsync(fd)\n            finally:os.close(fd)\n    sync_dir(p)\ndef check_path(p,uid,kind,mode=None,gid=None):\n    s=p.lstat()\n    need((stat.S_ISDIR(s.st_mode) if kind=="dir" else stat.S_ISREG(s.st_mode)) and s.st_uid==uid and not(s.st_mode&0o022),"Chemin TLS non protégé")\n    if kind=="file":need(s.st_nlink==1,"Lien matériel interdit")\n    if mode is not None:need(stat.S_IMODE(s.st_mode)==mode,"Permissions TLS incorrectes")\n    if gid is not None:need(s.st_gid==gid,"Groupe TLS incorrect")\n    return s\ndef scope(host,ip):\n    need(bool(re.fullmatch(r"interlink-[0-9a-f]{12}\\.local",host)),"Nom unique InterLink requis")\n    names=["permitted;DNS:"+host,"excluded;DNS:."+host,"excluded;IP:0:0:0:0:0:0:0:0/0:0:0:0:0:0:0:0"]\n    if ip is not None:\n        addr=ipaddress.IPv4Address(ip)\n        need(str(addr)==ip and any(addr in x for x in RFC1918),"IPv4 privée exacte requise")\n        names.append("permitted;IP:"+str(addr)+"/255.255.255.255")\n    else:names.append("excluded;IP:0.0.0.0/0.0.0.0")\n    return "critical,"+",".join(names)\ndef sign(root,host,ip,days=LEAF_DAYS):\n    renew=root/"renewal"\n    # root CA private key is absent; the retained CA is limited to this unit.\n    need(openssl("x509","-in",root/"ca.pem","-noout","-checkend",(days+2)*86400,check=False).returncode==0,"Autorité racine proche de l\'expiration")\n    need(openssl("x509","-in",root/"intermediate.pem","-noout","-checkend",(days+1)*86400,check=False).returncode==0,"Autorité de renouvellement proche de l\'expiration")\n    with tempfile.TemporaryDirectory(dir=root,prefix=".issue-") as raw:\n        t=Path(raw); ext=t/"leaf.cnf";csr=t/"leaf.csr"\n        # Include the exact name even in the IP certificate. Neither CA permits\n        # a public name, wildcard, another IP, or other subdomains.\n        sans="DNS:"+host+(",IP:"+ip if ip else "")\n        ext.write_text("basicConstraints=critical,CA:FALSE\\nkeyUsage=critical,digitalSignature,keyEncipherment\\nextendedKeyUsage=serverAuth\\nsubjectAltName="+sans+"\\n")\n        openssl("req","-new","-newkey","rsa:2048","-nodes","-subj","/CN="+host,"-keyout",root/"server.key","-out",csr)\n        openssl("x509","-req","-in",csr,"-CA",root/"intermediate.pem","-CAkey",renew/"intermediate.key","-set_serial","0x"+secrets.token_hex(16),"-out",root/"leaf.pem","-days",days,"-sha256","-extfile",ext)\n    (root/"server.crt").write_bytes((root/"leaf.pem").read_bytes()+(root/"intermediate.pem").read_bytes())\n    verify(root,host,ip)\ndef verify(root,host,ip):\n    scope(host,ip)\n    for identity,flag in [(host,"-verify_hostname")]+([(ip,"-verify_ip")] if ip else []):\n        openssl("verify","-purpose","sslserver","-CAfile",root/"ca.pem","-untrusted",root/"intermediate.pem",flag,identity,root/"leaf.pem")\n    need((root/"server.crt").read_bytes()==(root/"leaf.pem").read_bytes()+(root/"intermediate.pem").read_bytes(),"Chaîne TLS inattendue")\n    need(openssl("x509","-in",root/"ca.pem","-outform","DER").stdout==(root/"ca.cer").read_bytes(),"Racine publique incohérente")\n    ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER).load_cert_chain(str(root/"server.crt"),str(root/"server.key"))\ndef permissions(root,gid,uid=0):\n    os.chmod(root,0o750)\n    if os.geteuid()==0:os.chown(root,uid,gid)\n    for name in FILES:\n        f=root/name\n        os.chmod(f,0o640)\n        if os.geteuid()==0:os.chown(f,uid,gid)\n    renew=root/"renewal"\n    os.chmod(renew,0o700)\n    if os.geteuid()==0:os.chown(renew,uid,uid)\n    for f in renew.iterdir():\n        os.chmod(f,0o600)\n        if os.geteuid()==0:os.chown(f,uid,uid)\n    sync_files(root)\ndef generate(root,host,ip,gid,uid=0,days=LEAF_DAYS):\n    nc=scope(host,ip)\n    need(root.is_dir() and not root.is_symlink() and not list(root.iterdir()),"Dossier neuf requis")\n    os.chmod(root,0o700)\n    renew=root/"renewal";renew.mkdir(mode=0o700)\n    # tmpfs only. The root key is removed before the server certificate is issued.\n    need(set(run("/usr/bin/findmnt","-n","-o","FSTYPE","-T","/dev/shm").stdout.split())=={b"tmpfs"},"Zone temporaire mémoire indisponible")\n    with tempfile.TemporaryDirectory(dir="/dev/shm",prefix="interlink-root-") as raw:\n        t=Path(raw);k=t/"root.key";csr=t/"intermediate.csr"\n        openssl("req","-x509","-newkey","rsa:3072","-nodes","-sha256","-days",ROOT_DAYS,"-subj","/CN=InterLink CA "+secrets.token_hex(8),"-keyout",k,"-out",root/"ca.pem","-addext","basicConstraints=critical,CA:TRUE,pathlen:1","-addext","keyUsage=critical,keyCertSign,cRLSign","-addext","nameConstraints="+nc)\n        openssl("req","-new","-newkey","rsa:3072","-nodes","-subj","/CN=InterLink TLS "+host,"-keyout",renew/"intermediate.key","-out",csr)\n        ext=t/"intermediate.cnf";ext.write_text("basicConstraints=critical,CA:TRUE,pathlen:0\\nkeyUsage=critical,keyCertSign,cRLSign\\nnameConstraints="+nc+"\\nextendedKeyUsage=serverAuth\\n")\n        openssl("x509","-req","-in",csr,"-CA",root/"ca.pem","-CAkey",k,"-set_serial","0x"+secrets.token_hex(16),"-days",INTERMEDIATE_DAYS,"-sha256","-extfile",ext,"-out",root/"intermediate.pem")\n    (root/"ca.cer").write_bytes(openssl("x509","-in",root/"ca.pem","-outform","DER").stdout)\n    (renew/"identity.json").write_text(json.dumps({"format":FORMAT,"host":host,"ip":ip},sort_keys=True))\n    sign(root,host,ip,days);permissions(root,gid,uid)\ndef inspect(root,uid=0,gid=None):\n    s=check_path(root,uid,"dir",0o750,gid)\n    gid=s.st_gid\n    r=root/"renewal";check_path(r,uid,"dir",0o700,uid)\n    for f in FILES:check_path(root/f,uid,"file",0o640,gid)\n    for f in ("identity.json","intermediate.key"):check_path(r/f,uid,"file",0o600,uid)\n    need(set(x.name for x in r.iterdir())=={"identity.json","intermediate.key"},"Contenu privé inattendu")\n    identity=json.loads((r/"identity.json").read_text())\n    need(set(identity)=={"format","host","ip"} and identity["format"]==FORMAT,"Identité TLS incorrecte")\n    scope(identity["host"],identity["ip"])\n    return identity,gid\ndef is_due(root):\n    # checkend returns nonzero for expiry within threshold. It doesn\'t validate\n    # the current date; new chain verification will refuse a bad clock.\n    return openssl("x509","-in",root/"leaf.pem","-noout","-checkend",RENEW_DAYS*86400,check=False).returncode!=0\ndef prepare_renewal(root,staged,uid=0,force=False):\n    ident,gid=inspect(root,uid)\n    if not force and not is_due(root):return False\n    need(not list(staged.iterdir()),"Dossier de renouvellement non vide")\n    r=staged/"renewal";r.mkdir(mode=0o700)\n    for f in ("ca.pem","ca.cer","intermediate.pem"):shutil.copyfile(root/f,staged/f)\n    for f in ("identity.json","intermediate.key"):shutil.copyfile(root/"renewal"/f,r/f)\n    sign(staged,ident["host"],ident["ip"]);permissions(staged,gid,uid)\n    need((root/"ca.cer").read_bytes()==(staged/"ca.cer").read_bytes(),"Changement de racine interdit")\n    return True\ndef exchange(a,b):\n    # Linux renameat2(RENAME_EXCHANGE): both full directories remain consistent\n    # even if power is lost between the change and restart. Same filesystem.\n    lib=ctypes.CDLL(None,use_errno=True)\n    fn=lib.renameat2;fn.argtypes=[ctypes.c_int,ctypes.c_char_p,ctypes.c_int,ctypes.c_char_p,ctypes.c_uint];fn.restype=ctypes.c_int\n    if fn(-100,os.fsencode(a),-100,os.fsencode(b),2)!=0:raise OSError(ctypes.get_errno(),"Bascule TLS atomique non disponible")\n\ndef transaction(pairs,check):\n    swapped=[]\n    try:\n        for a,b in pairs:\n            exchange(a,b);swapped.append((a,b));sync_dir(a.parent);sync_dir(b.parent)\n        check()\n    except Exception:\n        for a,b in reversed(swapped):exchange(a,b);sync_dir(a.parent);sync_dir(b.parent)\n        raise\ndef service_active():\n    return run(SYS,"is-active","--quiet",SERVICE,check=False).returncode==0\ndef web_check():\n    run(SYS,"restart",SERVICE,timeout=30)\n    for _ in range(12):\n        c=http.client.HTTPConnection("127.0.0.1",8765,timeout=2)\n        try:\n            c.request("GET","/");r=c.getresponse()\n            if r.status==401 and "VTO Admin" in r.getheader("WWW-Authenticate","") and service_active():return\n        except (OSError,http.client.HTTPException):pass\n        finally:c.close()\n        time.sleep(1)\n    raise RuntimeError("Interface locale non vérifiée")\ndef listener_checks():\n    # Verify live HTTPS if a configured address is available. If no LAN is\n    # assigned yet, the verified leaf and local interface remain usable.\n    configs=json.loads((BASE/"lan.json").read_text())\n    initial=str(ipaddress.IPv4Interface(configs["interface"]).ip)\n    plan=json.loads((BASE/"discovery.json").read_text()) if (BASE/"discovery.json").exists() else None\n    rows=json.loads(run("/usr/sbin/ip","-j","-4","addr","show","scope","global").stdout)\n    ips=[a["local"] for d in rows if not plan or d.get("ifname")==plan["device"] for a in d.get("addr_info",[]) if a.get("family")=="inet"]\n    targets=[]\n    if initial in ips:targets.append((initial,initial,BASE/"tls"))\n    if plan and ips:\n        addr=initial if initial in ips else ips[0]\n        targets.append((addr,plan["hostname"],BASE/"tls-discovery"))\n    for addr,identity,root in targets:\n        context=ssl.create_default_context(cafile=str(root/"ca.pem"))\n        for _ in range(10):\n            try:\n                with socket.create_connection((addr,8443),timeout=2) as conn:\n                    with context.wrap_socket(conn,server_hostname=identity) as tls:\n                        tls.sendall(f"GET / HTTP/1.1\\r\\nHost: {identity}:8443\\r\\nConnection: close\\r\\n\\r\\n".encode("ascii"))\n                        response=http.client.HTTPResponse(tls);response.begin()\n                        if response.status==401 and "VTO Admin" in response.getheader("WWW-Authenticate",""):break\n            except (OSError,http.client.HTTPException):pass\n            time.sleep(1)\n        else:raise RuntimeError("HTTPS actif non vérifié")\ndef check_live():\n    web_check();listener_checks()\ndef renew_all(force=False):\n    staging=[];pairs=[];clean=False\n    try:\n        for name in ("tls","tls-discovery"):\n            root=BASE/name\n            if not (root/"renewal").exists():continue\n            stage=Path(tempfile.mkdtemp(dir=BASE,prefix=".tls-renew-"));staging.append(stage)\n            if prepare_renewal(root,stage,force=force):pairs.append((root,stage))\n        if not pairs:clean=True;print("HTTPS : aucun renouvellement requis (anciennes racines non modifiées).");return\n        was_active=service_active()\n        try:transaction(pairs,check_live if was_active else lambda:None)\n        except Exception:\n            if was_active:check_live()\n            raise\n        clean=True\n        print("HTTPS : renouvelé, même autorité ; SIP inchangé.")\n    finally:\n        for p in staging:\n            if clean and p.exists():shutil.rmtree(p)\ndef safe_write(path,data,mode):\n    need(not path.is_symlink(),"Lien inattendu")\n    fd,tmp=tempfile.mkstemp(dir=path.parent,prefix=".tls-")\n    try:\n        with os.fdopen(fd,"wb") as s:s.write(data);os.fchmod(s.fileno(),mode);s.flush();os.fsync(s.fileno())\n        os.replace(tmp,path);sync_dir(path.parent)\n    finally:\n        if os.path.exists(tmp):os.unlink(tmp)\ndef install_helper():\n    # Never install a root helper from the web updater. Explicit root fresh\n    # installer / root console only.\n    safe_write(HELPER,Path(__file__).read_bytes(),0o700)\n    safe_write(UNITS/"interlink-tls-renew.service",TIMED_SERVICE.encode(),0o644)\n    safe_write(UNITS/"interlink-tls-renew.timer",TIMED_TIMER.encode(),0o644)\n    run(SYS,"daemon-reload")\n    run(SYS,"enable","--now","interlink-tls-renew.timer")\ndef selftest():\n    uid=os.geteuid();gid=os.getegid()\n    with tempfile.TemporaryDirectory(prefix="interlink-tls-test-") as raw:\n        p=Path(raw);a=p/"tls";b=p/"staged";a.mkdir();b.mkdir()\n        host="interlink-123456abcdef.local";ip="192.168.10.44"\n        generate(a,host,ip,gid,uid,days=1);assert is_due(a)\n        old=(a/"leaf.pem").read_bytes();ca=(a/"ca.cer").read_bytes();key=(a/"server.key").read_bytes()\n        assert prepare_renewal(a,b,uid)\n        try:transaction([(a,b)],lambda:(_ for _ in ()).throw(RuntimeError("échec simulé")))\n        except RuntimeError:pass\n        assert (a/"leaf.pem").read_bytes()==old and (a/"ca.cer").read_bytes()==ca\n        transaction([(a,b)],lambda:verify(a,host,ip))\n        assert not is_due(a) and (a/"ca.cer").read_bytes()==ca and (a/"server.key").read_bytes()!=key\n        assert not list(p.rglob("root.key"))\n        try:\n            (a/"renewal").chmod(0o750);inspect(a,uid)\n        except RuntimeError:pass\n        else:raise AssertionError("permissions invalides acceptées")\n        (a/"renewal").chmod(0o700)\n        c=p/"named";c.mkdir();generate(c,host,None,gid,uid);verify(c,host,None)\n        assert not is_due(c)\n        print("TLS_SELFTEST_OK=true : renouvellement, clé serveur renouvelée, racine identique, retour arrière, permissions, nom seul.")\ndef migration_targets(expected):\n    host=socket.gethostname().lower()+".local"\n    need(host==expected+".local","Identité du boîtier différente")\n    scope(host,None)\n    check_path(BASE,0,"dir")\n    ip=str(ipaddress.IPv4Interface(json.loads((BASE/"lan.json").read_text())["interface"]).ip)\n    targets=[("tls",host,ip)]\n    if (BASE/"discovery.json").exists():\n        plan=json.loads((BASE/"discovery.json").read_text())\n        need(plan["hostname"]==host,"Nom de découverte inattendu")\n        targets.append(("tls-discovery",host,None))\n    return targets\n\ndef migration(expected,action):\n    targets=migration_targets(expected)\n    private=BASE/".tls-migration"\n    if action=="prepare-migration":\n        need(not private.exists(),"Migration déjà préparée : consulter l\'état avant de continuer")\n        private.mkdir(mode=0o700)\n        for name,host,ip in targets:\n            active=BASE/name\n            st=check_path(active,0,"dir",0o750)\n            need(not (active/"renewal").exists(),"Certificat déjà renouvelable")\n            for f in ("ca.cer","ca.pem","server.crt","server.key"):check_path(active/f,0,"file",0o640,st.st_gid)\n            new=private/name;new.mkdir(mode=0o700)\n            generate(new,host,ip,st.st_gid)\n            print(name+" : nouvelle racine SHA256 "+hashlib.sha256((new/"ca.cer").read_bytes()).hexdigest())\n        sync_dir(private);sync_dir(BASE)\n        print("Migration préparée. HTTPS en fonctionnement inchangé.")\n        return\n    check_path(private,0,"dir",0o700,0)\n    pairs=[]\n    for name,host,ip in targets:\n        active=BASE/name;other=private/name\n        check_path(active,0,"dir",0o750);check_path(other,0,"dir",0o750)\n        renewable=(active/"renewal").exists()\n        other_new=(other/"renewal").exists()\n        need(renewable!=other_new,"État de migration non reconnu")\n        current=active if renewable else other\n        ident,_=inspect(current)\n        need(ident["host"]==host and ident["ip"]==ip,"Périmètre TLS différent")\n        if action=="activate-migration":\n            need(not renewable,"Migration déjà active ou interrompue ; retour arrière avant nouvel essai")\n            verify(other,host,ip);pairs.append((active,other))\n        elif renewable:pairs.append((active,other))\n    if not pairs:print("Aucun changement requis.");return\n    need(service_active(),"Service web arrêté : migration refusée")\n    try:transaction(pairs,check_live)\n    except Exception:\n        check_live()\n        raise\n    print(("Migration HTTPS activée" if action=="activate-migration" else "Certificats précédents rétablis")+" ; SIP inchangé.")\n\ndef main():\n    parser=argparse.ArgumentParser()\n    parser.add_argument("action",choices=("selftest","install-helper","create","renew","status","prepare-migration","activate-migration","rollback-migration"))\n    parser.add_argument("--expected-host");parser.add_argument("--directory");parser.add_argument("--host");parser.add_argument("--ip");parser.add_argument("--gid",type=int)\n    args=parser.parse_args()\n    os.umask(0o077)\n    if args.action=="selftest":selftest();return\n    need(os.geteuid()==0,"Exécution root autorisée requise")\n    if args.action=="install-helper":install_helper();return\n    if args.action=="create":\n        need(args.directory and args.host and args.gid is not None,"Arguments manquants")\n        generate(Path(args.directory),args.host,args.ip,args.gid);return\n    check_path(BASE,0,"dir")\n    fd=os.open(BASE/".tls.lock",os.O_RDWR|os.O_CREAT|os.O_NOFOLLOW,0o600)\n    with os.fdopen(fd,"rb+") as lock:\n        meta=os.fstat(lock.fileno());need(stat.S_ISREG(meta.st_mode) and meta.st_uid==0 and meta.st_nlink==1 and stat.S_IMODE(meta.st_mode)==0o600,"Verrou TLS non protégé")\n        fcntl.flock(lock,fcntl.LOCK_EX)\n        if args.action=="renew":renew_all()\n        elif args.action.endswith("-migration"):migration(args.expected_host,args.action)\n        else:\n            for name in ("tls","tls-discovery"):\n                p=BASE/name\n                if not p.exists():continue\n                if not (p/"renewal").exists():print(name+": ancien certificat, pas de renouvellement autonome");continue\n                ident,_=inspect(p)\n                print(name+": "+ident["host"]+" ; racine SHA256 "+hashlib.sha256((p/"ca.cer").read_bytes()).hexdigest()+" ; "+openssl("x509","-in",p/"leaf.pem","-noout","-enddate").stdout.decode().strip())\nif __name__=="__main__":\n    try:main()\n    except Exception as e:\n        print("HTTPS : opération non confirmée ("+type(e).__name__+").",flush=True)\n        raise SystemExit(1)\n'
TLS_HELPER_PATH = Path("/usr/local/sbin/interlink-tls.py")

def setup_tls_helper():
    if os.geteuid()!=0: raise RuntimeError("Autorisation root nécessaire.")
    atomic(TLS_HELPER_PATH,TLS_HELPER_SOURCE);os.chown(TLS_HELPER_PATH,0,0);os.chmod(TLS_HELPER_PATH,0o700)
    subprocess.run(["/usr/bin/python3","-I",str(TLS_HELPER_PATH),"install-helper"],check=True,timeout=60)

def make_tls(directory,interface,hostname=None):
    """Create constrained, renewable certificates on a fresh installation only."""
    directory=Path(directory)
    host=discovery_hostname(socket.gethostname().lower()+".local")
    if hostname is not None and hostname!=host:raise ValueError("Identité TLS différente.")
    user=subprocess.run([SYSCTL,"show",WEB_UNIT,"--property=User","--value"],capture_output=True,text=True,check=True,timeout=10).stdout.strip()
    u=pwd.getpwnam(user)
    cmd=["/usr/bin/python3","-I",str(TLS_HELPER_PATH),"create","--directory",str(directory),"--host",host,"--gid",str(u.pw_gid)]
    if hostname is None:cmd+=["--ip",str(interface.ip)]
    subprocess.run(cmd,check=True,timeout=180)
    return hashlib.sha256((directory/"ca.cer").read_bytes()).hexdigest().upper()

def verify_https_listener(address,identity,ca):
    """Verify TLS identity, trust and the existing authentication challenge."""
    context=ssl.create_default_context(cafile=str(ca))
    for attempt in range(8):
        try:
            with socket.create_connection((str(address.ip),TLS_PORT),timeout=2) as conn:
                with context.wrap_socket(conn,server_hostname=identity) as client:
                    client.sendall(f"GET / HTTP/1.1\r\nHost: {identity}:{TLS_PORT}\r\nConnection: close\r\n\r\n".encode("ascii"))
                    response=http.client.HTTPResponse(client)
                    response.begin()
                    if response.status==401 and "VTO Admin" in response.getheader("WWW-Authenticate",""):
                        return
        except (OSError,http.client.HTTPException): pass
        time.sleep(1)
    raise RuntimeError("Écoute HTTPS authentifiée non vérifiée.")

def discovery_operator():
    if os.geteuid()!=0 or not os.environ.get("SUDO_USER") or os.environ["SUDO_USER"]=="root":
        raise SystemExit("Lancer avec sudo depuis le compte administrateur du Raspberry.")
    u=pwd.getpwnam(os.environ["SUDO_USER"])
    user=subprocess.run([SYSCTL,"show",WEB_UNIT,"--property=User","--value"],
                        capture_output=True,text=True,check=True,timeout=8).stdout.strip()
    if u.pw_name!=user or not APP.is_file() or not CREDENTIALS.is_file():
        raise SystemExit("Installation ou compte de maintenance incorrect.")
    if Path(__file__).read_bytes()!=APP.read_bytes():
        raise SystemExit("Installe d'abord exactement cette version de InterLink.")
    return u

def network_enable():
    """Explicit local bootstrap: web updates never execute uploaded Python as root."""
    u=discovery_operator()
    if not discovery_plan():raise SystemExit("Active d'abord le HTTPS par nom.")
    units={Path("/etc/systemd/system")/NET_ACTION:
               f"[Unit]\nDescription=RaSIP - transaction réseau\nAfter=network.target\n\n[Service]\nType=oneshot\nUser=root\nExecStart=/usr/bin/python3 -I {NET_HELPER} action\nTimeoutStartSec=180\nUMask=0077\n",
           Path("/etc/systemd/system")/NET_WATCH:
               f"[Unit]\nDescription=RaSIP - retour arrière réseau\nAfter=network.target\n\n[Service]\nType=oneshot\nUser=root\nExecStart=/usr/bin/python3 -I {NET_HELPER} watch\nTimeoutStartSec=180\nUMask=0077\n",
           Path("/etc/systemd/system")/NET_TIMER:
               f"[Unit]\nDescription=RaSIP - surveillance réseau indépendante\n\n[Timer]\nOnBootSec=8s\nOnUnitInactiveSec=3s\nAccuracySec=1s\nUnit={NET_WATCH}\n\n[Install]\nWantedBy=timers.target\n"}
    if any(p.exists() or p.is_symlink() for p in (NET_ROOT,NET_HELPER,NET_SUDOERS,*units)):
        raise SystemExit("Module réseau déjà présent ou installation partielle. Ne pas écraser une sauvegarde éventuelle.")
    if not re.fullmatch(r"[a-z_][a-z0-9_-]*",u.pw_name):raise SystemExit("Compte Linux incorrect.")
    rule=f"{u.pw_name} ALL=(root) NOPASSWD: {SYSCTL} --no-block start {NET_ACTION}\n"
    # Probe the exact backend before installing any root service or changing sudoers.
    with tempfile.TemporaryDirectory(prefix="rasip-network-") as td:
        p=Path(td)/"probe.py";p.write_text(NETWORK_HELPER_CODE)
        r=subprocess.run(["/usr/bin/python3","-I",str(p),"probe"],capture_output=True,text=True,timeout=30)
        if r.returncode:raise SystemExit("Module réseau non activé : "+(r.stderr.strip().splitlines()[-1] if r.stderr.strip() else "configuration non reconnue"))
        probe=json.loads(r.stdout)
        rules=Path(td)/"sudoers";rules.write_text(rule);os.chmod(rules,0o440)
        subprocess.run(["/usr/sbin/visudo","-cf",str(rules)],check=True)
    try:
        secure_root_dir(NET_ROOT,0o750,u.pw_gid)
        secure_root_dir(NET_ROOT/"incoming",0o770,u.pw_gid)
        atomic(NET_HELPER,NETWORK_HELPER_CODE);os.chown(NET_HELPER,0,0);os.chmod(NET_HELPER,0o700)
        for path,body in units.items():
            atomic(path,body);os.chown(path,0,0);os.chmod(path,0o644)
        atomic(NET_SUDOERS,rule);os.chown(NET_SUDOERS,0,0);os.chmod(NET_SUDOERS,0o440)
        atomic(NET_STATUS,json.dumps({"status":"ready","message":"Module réseau prêt. Applique et confirme depuis le nom HTTPS.","configured":probe["configured"]},ensure_ascii=False))
        os.chown(NET_STATUS,0,u.pw_gid);os.chmod(NET_STATUS,0o640)
        subprocess.run([SYSCTL,"daemon-reload"],check=True,timeout=10)
        subprocess.run([SYSCTL,"enable","--now",NET_TIMER],check=True,timeout=15)
        # OnBootSec may already be elapsed. The periodic watchdog must be armed.
        subprocess.run([SYSCTL,"is-active","--quiet",NET_TIMER],check=True,timeout=5)
    except Exception:
        subprocess.run([SYSCTL,"disable","--now",NET_TIMER],capture_output=True,timeout=15)
        for p in (NET_HELPER,NET_SUDOERS,*units):p.unlink(missing_ok=True)
        shutil.rmtree(NET_ROOT,ignore_errors=True)
        subprocess.run([SYSCTL,"daemon-reload"],check=True,timeout=10)
        raise SystemExit("Installation du module réseau annulée. Paramètres réseau inchangés.")
    print("Module réseau boîtier InterLink activé pour",probe["device"])
    print("Mode actuel :",probe["configured"]["mode"],"; adresse :",probe["live"]["addresses"][0]["cidr"])
    print("Surveillance indépendante active. Aucun réglage réseau ou SIP modifié.")
    print(f"Ouvre https://{probe['hostname']}:{TLS_PORT}/#reseau")

def network_upgrade():
    """Replace the narrow root helper only from a separately authorized SSH run."""
    discovery_operator()
    watch_path=Path("/etc/systemd/system")/NET_WATCH
    expected=f"[Unit]\nDescription=RaSIP - retour arrière réseau\nAfter=network.target\n\n[Service]\nType=oneshot\nUser=root\nExecStart=/usr/bin/python3 -I {NET_HELPER} watch\nTimeoutStartSec=120\nUMask=0077\n"
    replacement=expected.replace("TimeoutStartSec=120","TimeoutStartSec=180")
    for path in (NET_HELPER,NET_STATUS,watch_path):
        if path.is_symlink() or not path.is_file() or path.stat().st_uid!=0 or path.stat().st_mode&0o022:
            raise SystemExit("Module réseau non installé ou personnalisé : mise à jour refusée.")
    previous=NET_HELPER.read_text();previous_watch=watch_path.read_text()
    if previous_watch not in (expected,replacement):
        raise SystemExit("Service de surveillance personnalisé : mise à jour refusée.")
    if network_busy() or update_busy():raise SystemExit("Attends la fin de l'opération en cours.")
    with tempfile.TemporaryDirectory(prefix="rasip-network-") as raw:
        p=Path(raw)/"probe.py";p.write_text(NETWORK_HELPER_CODE)
        r=subprocess.run(["/usr/bin/python3","-I",str(p),"probe"],capture_output=True,text=True,timeout=30)
        if r.returncode:raise SystemExit("Module réseau inchangé : "+(r.stderr.strip().splitlines()[-1] if r.stderr.strip() else "configuration non reconnue"))
    changed=False;paused=False
    def command(*args):subprocess.run([SYSCTL,*args],check=True,timeout=25)
    try:
        command("stop",WEB_UNIT)
        if network_busy() or update_busy():raise RuntimeError("Opération en cours.")
        paused=True
        command("stop",NET_TIMER,NET_WATCH)
        changed=True
        atomic(NET_HELPER,NETWORK_HELPER_CODE);os.chown(NET_HELPER,0,0);os.chmod(NET_HELPER,0o700)
        atomic(watch_path,replacement);os.chown(watch_path,0,0);os.chmod(watch_path,0o644)
        command("daemon-reload")
        command("start",NET_TIMER)
        command("is-active","--quiet",NET_TIMER)
        command("start",WEB_UNIT)
        command("is-active","--quiet",WEB_UNIT)
    except Exception:
        if changed:
            atomic(NET_HELPER,previous);os.chown(NET_HELPER,0,0);os.chmod(NET_HELPER,0o700)
            atomic(watch_path,previous_watch);os.chown(watch_path,0,0);os.chmod(watch_path,0o644)
            command("daemon-reload")
        if paused:command("start",NET_TIMER)
        command("start",WEB_UNIT)
        raise SystemExit("Module réseau précédent conservé. Aucun réglage IP modifié.")
    print("Module réseau mis à jour : retrait mDNS avant changement IPv4, puis nouvelle annonce.")
    print("Surveillance active. Adresse IP, comptes SIP et certificats inchangés.")

def lan_discovery_enable(device):
    u=discovery_operator()
    device=discovery_device(device)
    hostname=discovery_hostname(socket.gethostname().lower()+".local")
    if not LAN_CONF.is_file() or not (TLS_DIR/"ca.pem").is_file():
        raise SystemExit("Active d'abord le HTTPS LAN classique.")
    if DISCOVERY_CONF.exists() or DISCOVERY_TLS.exists():
        raise SystemExit("Accès par nom déjà configuré ou dossier existant : rien n'a été changé.")
    initial=lan_interface(json.loads(LAN_CONF.read_text())["interface"])
    plan={"device":device,"hostname":hostname,"initial":str(initial)}
    address=discovery_address(plan)
    if address!=initial:
        raise SystemExit("L'adresse initiale HTTPS doit être actuellement présente sur cette interface.")
    resolver=shutil.which("avahi-resolve-host-name")
    if not resolver:
        raise SystemExit("Installe avahi-daemon et avahi-utils avant l'activation.")
    check=subprocess.run([resolver,"-4",hostname],capture_output=True,text=True,timeout=10)
    found=[line.split() for line in check.stdout.splitlines()]
    if check.returncode or not any(len(line)==2 and line[0].rstrip(".").lower()==hostname and line[1]==str(address.ip) for line in found):
        raise SystemExit("Nom mDNS non vérifié sur l'adresse actuelle. Rien n'a été changé.")
    verify_https_listener(address,str(address.ip),TLS_DIR/"ca.pem")
    # Keep the existing certificate and LAN file byte for byte.
    with tempfile.TemporaryDirectory(prefix="vto-discovery-",dir=str(LAN_CONF.parent)) as td:
        staged=Path(td)/"tls";staged.mkdir(mode=0o700)
        shared=(TLS_DIR/"renewal"/"identity.json").is_file()
        if shared:
            for name in ("ca.pem","ca.cer"):
                shutil.copyfile(TLS_DIR/name,staged/name);os.chown(staged/name,0,u.pw_gid);os.chmod(staged/name,0o640)
            digest=hashlib.sha256((staged/"ca.cer").read_bytes()).hexdigest().upper()
        else: digest=make_tls(staged,address,hostname)
        os.chown(staged,0,u.pw_gid);os.chmod(staged,0o750)
        # La clé de signature dans renewal/ reste inaccessible au service web.
        os.rename(staged,DISCOVERY_TLS)
    try:
        atomic(DISCOVERY_CONF,json.dumps({"device":device,"hostname":hostname,"shared_tls":shared}))
        os.chown(DISCOVERY_CONF,0,u.pw_gid);os.chmod(DISCOVERY_CONF,0o640)
        subprocess.run([SYSCTL,"restart",WEB_UNIT],check=True,timeout=20)
        verify_https_listener(address,hostname,DISCOVERY_TLS/"ca.pem")
        verify_https_listener(address,str(address.ip),TLS_DIR/"ca.pem")
    except Exception:
        DISCOVERY_CONF.unlink(missing_ok=True)
        shutil.rmtree(DISCOVERY_TLS)
        subprocess.run([SYSCTL,"restart",WEB_UNIT],check=True,timeout=20)
        verify_https_listener(address,str(address.ip),TLS_DIR/"ca.pem")
        raise SystemExit("Activation annulée : ancien accès HTTPS restauré.")
    print("Adresse HTTPS par nom :",f"https://{hostname}:{TLS_PORT}")
    print("Ancien accès HTTPS conservé :",f"https://{address.ip}:{TLS_PORT}")
    print("Nouveau certificat PUBLIC :",DISCOVERY_TLS/"ca.cer")
    print("Empreinte SHA256 :",digest)
    print("Vérifie et installe uniquement ce certificat public sur l'ordinateur de maintenance.")
    print("Aucun paramètre réseau ni compte SIP modifié.")

def lan_discovery_disable():
    u=discovery_operator()
    plan=discovery_plan()
    if not plan: raise SystemExit("Accès par nom non activé.")
    address=discovery_address(plan)
    if address!=lan_interface(plan["initial"]):
        raise SystemExit("L'ancienne adresse HTTPS n'est plus présente. Retour arrière refusé.")
    previous=DISCOVERY_CONF.read_text()
    DISCOVERY_CONF.unlink()
    try:
        subprocess.run([SYSCTL,"restart",WEB_UNIT],check=True,timeout=20)
        verify_https_listener(address,str(address.ip),TLS_DIR/"ca.pem")
    except Exception:
        atomic(DISCOVERY_CONF,previous)
        os.chown(DISCOVERY_CONF,0,u.pw_gid);os.chmod(DISCOVERY_CONF,0o640)
        subprocess.run([SYSCTL,"restart",WEB_UNIT],check=True,timeout=20)
        raise SystemExit("Retour arrière impossible : configuration par nom rétablie.")
    shutil.rmtree(DISCOVERY_TLS)
    print("Accès HTTPS initial rétabli. SIP inchangé.")

def lan_enable(value):
    if os.geteuid()!=0 or not os.environ.get("SUDO_USER") or os.environ["SUDO_USER"]=="root":
        raise SystemExit("Lancer avec sudo depuis le compte administrateur du Raspberry.")
    u=pwd.getpwnam(os.environ["SUDO_USER"])
    if not APP.is_file() or not CREDENTIALS.is_file(): raise SystemExit("Installer InterLink d'abord.")
    user=subprocess.run([SYSCTL,"show",WEB_UNIT,"--property=User","--value"],
                        capture_output=True,text=True,check=True).stdout.strip()
    if user!=u.pw_name: raise SystemExit("Utilisateur du service différent.")
    interface=lan_interface(value)
    # Verify the specified address and prefix are actually installed on this device.
    interfaces=json.loads(subprocess.run(["ip","-j","-4","addr","show"],capture_output=True,text=True,check=True).stdout)
    choices={f"{a['local']}/{a['prefixlen']}" for dev in interfaces for a in dev.get("addr_info",[]) if a.get("family")=="inet"}
    if str(interface) not in choices: raise SystemExit("Adresse/masque absents de la machine. Vérifie avec ip -4 -br addr.")
    if not Path("/usr/bin/openssl").is_file(): raise SystemExit("Installe openssl puis relance la commande.")
    if LAN_CONF.exists() or TLS_DIR.exists():
        raise SystemExit("Certificat LAN déjà créé. Ne pas le remplacer sans examiner sa configuration.")
    with tempfile.TemporaryDirectory(prefix="vto-tls-",dir="/etc/vto-admin") as td:
        staged=Path(td)/"tls";staged.mkdir(mode=0o700)
        fingerprint=make_tls(staged,interface)
        os.chown(staged,0,u.pw_gid);os.chmod(staged,0o750)
        # La clé de signature dans renewal/ reste inaccessible au service web.
        os.rename(staged,TLS_DIR)
    try:
        atomic(LAN_CONF,json.dumps({"interface":str(interface)}));os.chown(LAN_CONF,0,u.pw_gid);os.chmod(LAN_CONF,0o640)
        subprocess.run([SYSCTL,"restart",WEB_UNIT],check=True)
        time.sleep(2)
        subprocess.run([SYSCTL,"is-active","--quiet",WEB_UNIT],check=True)
        context=ssl.create_default_context(cafile=str(TLS_DIR/"ca.pem"))
        for attempt in range(5):
            try:
                with socket.create_connection((str(interface.ip),TLS_PORT),timeout=2) as conn:
                    with context.wrap_socket(conn,server_hostname=str(interface.ip)):
                        break
            except OSError:
                time.sleep(2)
        else:
            raise RuntimeError("Écoute HTTPS non vérifiée.")
    except Exception:
        LAN_CONF.unlink(missing_ok=True)
        shutil.rmtree(TLS_DIR,ignore_errors=True)
        subprocess.run([SYSCTL,"restart",WEB_UNIT],check=True)
        raise SystemExit("Échec HTTPS : accès SSH préservé.")
    print("Adresse HTTPS :",f"https://{interface.ip}:{TLS_PORT}")
    print("Certificat PUBLIC :",TLS_DIR/"ca.cer")
    print("Empreinte SHA256 :",fingerprint)
    print("Installe uniquement ce certificat public vérifié sur ton ordinateur de maintenance.")
    print("Le service SIP n'a pas été redémarré.")

def lan_disable():
    if os.geteuid()!=0: raise SystemExit("Lancer avec sudo.")
    # Keep the certificate for a later explicit reactivation; disable the listener.
    if LAN_CONF.exists(): LAN_CONF.rename(LAN_CONF.with_suffix(".disabled"))
    subprocess.run([SYSCTL,"restart",WEB_UNIT],check=True)
    print("Accès HTTPS LAN désactivé ; tunnel SSH toujours disponible.")

if __name__=="__main__":
    if len(sys.argv)==2 and sys.argv[1]=="install": install()
    elif len(sys.argv)==2 and sys.argv[1]=="serve": serve()
    elif len(sys.argv)==2 and sys.argv[1]=="upgrade": upgrade()
    elif len(sys.argv)==2 and sys.argv[1]=="access-recovery-enable": access_recovery_enable()
    elif len(sys.argv)==2 and sys.argv[1]=="recovery-mirror-enable": recovery_mirror_enable()
    elif len(sys.argv)==3 and sys.argv[1]=="lan-enable": lan_enable(sys.argv[2])
    elif len(sys.argv)==3 and sys.argv[1]=="lan-discovery-enable": lan_discovery_enable(sys.argv[2])
    elif len(sys.argv)==2 and sys.argv[1]=="lan-discovery-disable": lan_discovery_disable()
    elif len(sys.argv)==2 and sys.argv[1]=="network-enable": network_enable()
    elif len(sys.argv)==2 and sys.argv[1]=="network-upgrade": network_upgrade()
    elif len(sys.argv)==2 and sys.argv[1]=="lan-disable": lan_disable()
    else: raise SystemExit("Usage : sudo python3 vto-admin.py install|upgrade|recovery-mirror-enable|lan-enable IP/PREFIXE|lan-disable|lan-discovery-enable INTERFACE|lan-discovery-disable|network-enable|network-upgrade | python3 vto-admin.py serve")
