"""Validate and compare two cold builds, including full dependent object and statement logs."""
from pathlib import Path
from hashlib import sha256
import re,json,sys
root=Path(__file__).resolve().parent
def check(p,label):
 if not p: raise ValueError(label)
def sha(p):return sha256(p.read_bytes()).hexdigest()
def inspect(o):
 d=json.loads((o/'receipt.json').read_bytes())
 check(d.get('passed'),'incomplete run')
 check(d['verifier']==sha(root/'verify.py') and d['lock']==sha(root/'lock.json'),'verifier')
 lock=json.loads((root/'lock.json').read_bytes())
 check(lock['version']==d['version'] and lock['tool']==d['tool'],'tool')
 for m,h in d['sources'].items():check(sha((root if m=='Replay' else root/'Lean')/(m+'.lean'))==h,m)
 check(len(d['calls'])==len(d['modules'])+3,'number of calls')
 check(list(d['modules'])==lock['modules']==list(d['objects']),'closure')
 for c in d['calls']:
  for ch in ['stdout','stderr']:check(sha(o/(c['tag']+'.'+ch))==c[ch],c['tag']+ch)
  check(c['exit']==0 and c['stderr']==sha256(b'').hexdigest(),'exit')
 check(sha(o/'external.json')==d['external'],'external')
 base=json.loads((o/'external.json').read_bytes())
 check(base==lock['external'] and len(base)==d['nBase']==2765,'base lock')
 replay=(o/'Replay.stdout').read_text(encoding='utf8')
 ax=re.findall(r'^AX (\w+) (.+?) #\[([^\]]*)\]$',replay,re.M)
 check(len(ax)==len({n for _,n,_ in ax})==d['declarations']==sum(d['modules'].values()),'unique names')
 check(len(re.findall(r'^THEOREM ',replay,re.M))==d['theorems'],'theorems')
 check(sorted({t.strip() for _,_,a in ax for t in a.split(',') if t.strip()})==d['axioms']==['Classical.choice','Quot.sound','propext'],'axioms')
 check(replay.rstrip().endswith(f"PASS kernel replay: {len(d['modules'])} modules, {len(ax)} declarations, {d['theorems']} theorems"),'replay')
 check(all(sum(m==n for n,_,_ in ax)==a for m,a in d['modules'].items()),'per-module')
 check(all(d['objects'][m]==v for m,v in lock['parentObject'].items()),'parent object digest')
 for k,f in [('rows', 'rows.csv'), ('witness', 'witness.json'), ('seeds', 'seeds.json'), ('tight_rows', 'tight-rows.csv'), ('tight_witness', 'tight-witness.json'), ('tight_seeds', 'tight-seeds.json')]:
  check(sha(root/f)==d['tables'][k]==lock[k],k)
 check(all(d['sources'][m]==v for m,v in lock['parents'].items()),'parent source digest')
 check(set(d['probes'])<={n for _,n,_ in ax},'entry points')
 check([e['tag'] for e in d['calls']]==['version',*lock['modules'],'Audit','Replay'],'commands')
 check(replay.count('AXIOMS '+str(d['declarations'])+' declarations, '+str(d['visited'])+' visited,')==2,'closure audit')
 check((o/'version.stdout').read_text('utf8').strip()==d['version'],'binary version')
 return d
paths=[Path(v) for v in sys.argv[1:]] or [root/'evidence'/v for v in ('A','B')]
check(len(paths)==2 and paths[0].resolve()!=paths[1].resolve(),'two distinct builds')
a,b=map(inspect,paths)
for k in a:
 if k!='calls':check(a[k]==b[k],k)
for x,y in zip(a['calls'],b['calls']):
 for k in ('tag','cmd','exit','stdout','stderr'):check(x[k]==y[k],x['tag']+k)
check(sha(paths[0]/'Audit.lean')==sha(paths[1]/'Audit.lean'),'probes')
out={k:a[k] for k in ('version','tool','nBase','visited','tables','declarations','theorems','modules','probes','axioms','passed')}
out.update(callsPerRound=len(a['calls']),minFreeMiB=[min(c['minFreeMiB'] for c in w['calls']) for w in [a,b]],externalHash=a['external'])
print(json.dumps(out,indent=1))
