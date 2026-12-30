"""Finite proof checks with Python 3.11+. --lean also audits recorded build receipts.
--discover rebuilds all distance certificates, without compiling the C search code.
"""
from pathlib import Path
import argparse,json,hashlib,re,sys,subprocess

p=Path(__file__).resolve().parent
def need(v,x):
    if not v:raise ValueError(x)
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def load(f):return json.loads(f.read_bytes())
def run(name,*args):
    v=subprocess.run([sys.executable,'-B','-X','utf8',str(p/name),*args],
                     cwd=p,capture_output=True,encoding='utf8')
    need(v.returncode==0 and not v.stderr,(name,v.stderr,v.stdout[-400:]))
    return v.stdout

def extra():
    r=p/'Cross';o=r/'evidence'
    d=load(o/'receipt.json');lock=load(r/'lock.json')
    need(d.get('passed') and d['verifier']==sha(r/'verify.py') and d['lock']==sha(r/'lock.json'),'supplement receipt')
    need(lock['parentLock']==sha(p/'lock.json'),'root lock')
    need(d['tool']==lock['tool'] and d['version']==lock['version'],'tool')
    need(lock['modules']==list(d['modules'])==list(d['objects']),'module list')
    need(all(sha(r/name)==s==lock[name] for name,s in d['tables'].items()),'tables')
    for n,v in d['sources'].items():
        f=(r if n=='Replay' else p/'Lean' if n in lock['parents'] else r/'Lean')/(n+'.lean')
        need(sha(f)==v,n)
    need(all(d['objects'][n]==v for n,v in lock['parentObject'].items()),'parent objects')
    need([a['tag'] for a in d['calls']]==['version',*lock['modules'],'Audit','Replay'],'calls')
    for c in d['calls']:
        need(c['exit']==0 and not (o/(c['tag']+'.stderr')).stat().st_size,'status')
        for ext in ['stderr','stdout']:need(sha(o/(c['tag']+'.'+ext))==c[ext],'output')
    need(d['external']==sha(o/'external.json') and load(o/'external.json')==lock['external'] and
         len(lock['external'])==2765,'deps')
    s=(o/'Replay.stdout').read_text(encoding='utf8')
    ax=re.findall(r'^AX (\w+) (.+?) #\[([^\]]*)\]$',s,re.M)
    need(len(ax)==len({n for _,n,_ in ax})==d['declarations']==sum(d['modules'].values()),'unique')
    need(sorted({v.strip() for _,_,lst in ax for v in lst.split(',') if v.strip()})==
         d['axioms']==['Classical.choice','Quot.sound','propext'],'axiom union')
    need(all(sum(n==k for n,_,_ in ax)==v for k,v in d['modules'].items()),'batches')
    need(set(d['probes'])<={n for _,n,_ in ax},'interfaces')
    need(s.count('AXIOMS '+str(d['declarations'])+' declarations, '+str(d['visited'])+' visited,')==2,'closure')
    need(len(re.findall(r'^THEOREM ',s,re.M))==d['theorems'],'theorems')
    need(s.rstrip().endswith(f"PASS kernel replay: {len(d['modules'])} modules, {len(ax)} declarations, {d['theorems']} theorems"),'replay')
    return d['declarations'],d['theorems'],d['visited']

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--lean',action='store_true')
    a.add_argument('--discover',action='store_true')
    a.add_argument('--finite-only',action='store_true',help='do not check the distribution manifest')
    opt=a.parse_args()
    if not opt.finite_only:
        seen=set()
        for row in (p/'SHA256SUMS.txt').read_text(encoding='utf8').splitlines():
            h,name=row.split('  ',1);f=(p/name).resolve()
            need(f.is_relative_to(p) and f not in seen and sha(f)==h,name)
            seen.add(f)
        print('PASS manifest',len(seen),flush=True)
    z={}
    for name,r in [('audit','tables'),('distance','distance'),('normal','normal'),('paired','paired'),
                   ('local','local'),('Cross/twolayers','two'),('Cross/equation','equation')]:
        x=json.loads(run(name+'.py'))
        need(x==load(p/'evidence'/(r+'.json')),r)
        z[r]=x;print('PASS',r,flush=True)
    need(all(z['normal'][v]==z['paired'][v] for v in ('hits','sharp')),'normal forms')
    need(set(z['tables']['joint'])=={'3-3','3-4','4-3','4-4'},'sharp labels')
    if opt.discover:print(run('repair.py'),end='',flush=True)
    if opt.lean:
        c=json.loads(run('compare.py'))
        need(c==load(p/'evidence/comparison.json'),'main receipts')
        print('PASS main',c['declarations'],c['theorems'],c['visited'])
        print('PASS supplement',*extra())
    print('PASS all requested checks')
if __name__=='__main__':main()

