"""Cross-check two finished clean-run receipts and the saved logs and sources."""
import hashlib, json, argparse, re
from pathlib import Path
root=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument('a',nargs='?',type=Path,default=root/'evidence/A')
parser.add_argument('b',nargs='?',type=Path,default=root/'evidence/B')
opt=parser.parse_args()
def need(x): 
    if not x:raise RuntimeError("comparison failed")
def sha(x):return hashlib.sha256(x.read_bytes()).hexdigest()
lock=json.loads((root/'lock.json').read_bytes())
def check(d):
    obj=json.loads((d/'receipt.json').read_bytes())
    need(obj['passed'] and obj['external']==len(lock['external']))
    need(obj['version']==lock['version'] and obj['tool']==lock['tool'])
    need(all(sha(root/p)==h for p,h in obj['inputs'].items()))
    need([call['tag'] for call in obj['calls']]==['version',*lock['modules'],'Audit','Replay'])
    for call in obj['calls']:
        name=call['tag']
        need(call['exit']==0 and not (d/(name+'.stderr')).stat().st_size)
        for ext in ['stdout','stderr']:need(sha(d/(name+'.'+ext))==call[ext])
    r=(d/'Replay.stdout').read_text('utf8')
    ax=re.findall(r'^AX (\w+) (.+?) #\[([^\]]*)\]$',r,re.M)
    need(set(n for _,n,_ in ax)==set(re.findall(r'^(?:THEOREM|DECL) (.+)$',r,re.M)))
    need(len(ax)==len({n for _,n,_ in ax})==obj['declarations']==sum(obj['modules'].values()))
    need(all(obj['modules'][m]==sum(k==m for k,_,_ in ax) for m in lock['modules']))
    need(len(re.findall(r'^THEOREM ',r,re.M))==obj['theorems'])
    need(len(re.findall(r'^AXIOMS ',r,re.M))==2 and 'DUPLICATE' not in r)
    need({a.strip() for _,_,s in ax for a in s.split(',') if a.strip()}==set(obj['axioms'])=={'propext','Classical.choice','Quot.sound'})
    need('PASS kernel replay:' in r and 'sorryAx' not in r)
    return obj
a,b=opt.a.resolve(),opt.b.resolve()
need(a!=b)
X,Y=check(a),check(b)
need({k:v for k,v in X.items() if k!='calls'}=={k:v for k,v in Y.items() if k!='calls'})
need(sha(a/'Audit.lean')==sha(b/'Audit.lean'))
for x,y in zip(X['calls'],Y['calls']):
    need(all(x[k]==y[k] for k in ['tag','cmd','exit','stdout','stderr']))
print(json.dumps(dict(passed=True,matching=['project sources','10 project olean hashes','tool and dependencies',
    'probes','Audit.lean','commands','all stdout and stderr hashes','modules and counts'],
    **{k:X[k] for k in ['version','modules','theorems','declarations','visited','axioms','external']},
    probes=len(X['probes']),calls_per_run=len(X['calls']),
    minimumFreeMiB=[min(c['minFreeMiB'] for c in Z['calls']) for Z in [X,Y]],
    totalSeconds=[round(sum(c['seconds'] for c in Z['calls']),2) for Z in [X,Y]]),indent=2))
