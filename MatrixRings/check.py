
"""Fast verification. This checks saved evidence; rebuild.py runs Lean and replays the kernel."""
from pathlib import Path
import hashlib,json,subprocess,sys,re
base=Path(__file__).resolve().parent
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def rd(p):return (base/p).read_text(encoding='utf-8-sig')
def require(c,t):
 if not c:raise SystemExit('FAILED '+str(t))
entries={}
for line in rd('SHA256SUMS').splitlines():
 h,rel=line.split('  ',1)
 p=(base/rel).resolve()
 require(p.is_relative_to(base) and p.is_file() and rel not in entries and sha(p)==h,rel)
 entries[rel]=h
print('Checksums OK',len(entries),flush=True)
build=rd('verification/build.txt')
inventory=rd('verification/replay.txt')
api=rd('verification/interface.txt')
require(not re.search(r'(?i)\bpanic\b|duplicate normalized declaration|uncaught exception|internal error|\berror:|\bwarning:',build+inventory+api),'diagnostic in verification log')
require(build.count('stderr empty diagnostics none')==20,'stderr completeness')
require(inventory.splitlines()[-1]=='PASS kernel replay: 18 modules, 1172 declarations, 1031 theorems','replay trailer')
require('PASS isolated compilation and verification' in build,'no isolated verification')
require(len(re.findall('^EXIT 0 ',build,re.M))==20,'Lean exits')
require('warning:' not in api and 'error:' not in api,'interface diagnostics')
require('IMPORTS_SHA256 '+sha(base/'verification/dependencies.tsv') in build,'external evidence')
for h,p in re.findall(r'^SOURCE ([a-f0-9]{64})  (.+)$',build,re.M):
 require(sha(base/'Lean'/p)==h,p)
sources=set(re.findall(r'^SOURCE \w+  (.+\.lean)$',build,re.M))
require(sources=={p.relative_to(base/'Lean').as_posix() for p in (base/'Lean').rglob('*.lean')},'source set')
mods=dict(re.findall(r'^MODULE (\S+) (\d+)$',inventory,re.M))
batches=re.findall(r'^BATCH (\S+) (\d+)$',inventory,re.M)
require(len(batches)==18 and dict(batches)==mods and sum(int(b) for _,b in batches)==1172,'kernel batch coverage')
names=re.findall(r'^(?:THEOREM|DECL) (.+)$',inventory,re.M)
dups=re.findall(r'^DUPLICATE (.+)$',inventory,re.M)
require(len(set(names))==len(names) and len(mods)==18 and sum(map(int,mods.values()))==len(names)+len(dups),'inventory')
require({f+'.lean' for f in mods}=={s for s in sources if '/' not in s},'modules')
require('PASS kernel replay: 18 modules, '+str(len(names))+' declarations' in inventory,'replay result')
unions=re.findall(r'^AXIOMS (\d+) declarations, (\d+) visited, union #\[(.+)\]$',inventory,re.M)
require(len(unions)==2 and unions[0]==unions[1],'dependency traversal')
require(int(unions[0][0])==len(names) and set(unions[0][2].split(', '))=={'propext','Classical.choice','Quot.sound'},'axioms')
for n in ['Eight.lower','Eight.attained','Eight.sharp','Eight.reverse_sum','Eight.exhausted',
          'Binary.witness','Binary.simultaneous','R10.same_values','A1.f_spec']:
 require("THEOREM "+n+"\n" in inventory and ("'"+n+"' ") in api,n)
print('Saved isolated build, literal interfaces, kernel replay and axiom inventories OK',flush=True)
for f in ('independent','paired_cycles','orbit_search'):
 p=subprocess.run([sys.executable,'-B','-X','utf8',str(base/(f+'.py'))],cwd=base,capture_output=True)
 if p.returncode!=0:raise SystemExit((p.stderr+p.stdout).decode('utf8','replace'))
 out=p.stdout.decode('utf8').replace('\r\n','\n').strip()
 require(out==rd('verification/'+f+'.txt').strip(),f)
 print(out,flush=True)
print('PASS fast checks. Run rebuild.py under windows_limit.py for a new Lean verification.')
