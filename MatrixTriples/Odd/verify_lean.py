"""Check receipts or perform a serial Lean 4.19 rebuild and kernel replays.
In a fresh rebuild no project olean is taken from a different build directory.
"""
from pathlib import Path
import os,re,hashlib,json,shutil,subprocess,argparse,time,ctypes
root=Path(__file__).resolve().parent
main='R10Core FieldInstance Original OrbitBound Compression Encode Cross Patterns Data Page0 Page1 Page2 Page3 Page4 Page5 Page6 Cert Minimum'.split()
extra=['R10Core','Peel']
mods=main+['Peel']
checks=['Sharp.joint','Sharp.simultaneous','Sharp.crossing_lower','Nineteen.required','Projective.templates','Prescribed.inject','Prescribed.avoid']
lock=json.loads((root/'lean-lock.json').read_bytes())
cfgpath=Path('lean-config.json')
def sha(f):
    with f.open('rb') as t:return hashlib.file_digest(t,'sha256').hexdigest()
def require(ok,msg):
    if not ok:raise ValueError(msg)
def src(m):return (root/'Lean' if m in mods else root)/(m+'.lean')
def report(m,w,live=False):
    expected=main if m=='Replay' else extra
    log=(w/(m+'.stdout')).read_text('utf8')
    require(not (w/(m+'.stderr')).read_bytes(),m+' stderr')
    require(not re.search(r'^(DUPLICATE|error:|warning:|uncaught|panic)',log,re.M),m+' diagnostics')
    batches={k:int(v) for k,v in re.findall(r'^BATCH (\w+) (\d+)$',log,re.M)}
    require(list(batches)==expected and all(batches.values()),'module list')
    n=sum(batches.values())
    allax=re.findall(r'^AX (\w+) (.+?) #\[([^\]]*)\]$',log,re.M)
    permitted=['Classical.choice','Quot.sound','propext']
    union=sorted({u.strip() for _,_,v in allax for u in v.split(',') if u.strip()})
    require(union==permitted,'axioms')
    require(n==len(allax)==len(set(x[1] for x in allax)),'declarations')
    require(all(sum(a==k for a,b,c in allax)==v for k,v in batches.items()),'batch totals')
    require(set(checks[:5] if m=='Replay' else checks[5:])<={x[1] for x in allax},'probes')
    walk=re.findall(r'^AXIOMS (\d+) declarations, (\d+) visited,',log,re.M)
    require(len(walk)==2 and walk[0]==walk[1] and int(walk[0][0])==n,'traversal')
    nt=len(re.findall('^THEOREM ',log,re.M))
    require(log.rstrip().endswith(f'PASS kernel replay: {len(expected)} modules, {n} declarations, {nt} theorems'),'status')
    deps=dict(re.findall(r'^IMPORT\t([^\t]+)\t(.+)$',log,re.M))
    require(len(deps)==(2765 if m=='Replay' else 2762) and deps.keys()<=lock['external'].keys(),'libraries')
    if live:
        for k,p in deps.items():require(sha(Path(p))==lock['external'][k],k)
    return dict(passed=True,modules=batches,declarations=n,theorems=nt,imports=len(deps),visited=int(walk[0][1]),axioms=union,log=sha(w/(m+'.stdout')))
def sources():
    require({k.stem for k in (root/'Lean').glob('*.lean')}==set(mods),'unexpected Lean files')
    s={m:sha(src(m)) for m in mods+['Replay','ReplayPeel','Audit']}
    for k,v in lock['parents'].items():require(s[k]==v,k)
    for m in mods:
        t=src(m).read_text('utf8')
        require(not re.search(r'\b(unsafe|partial|axiom|admit|sorry|sorryAx|native_decide|ofReduce\w*|implemented_by|skipKernelTC|run_tac|run_cmd|extern|trustCompiler|initialize|opaque)\b|#(?:eval|run)',t),m)
        for dep in re.findall(r'^import +([\w.]+)',t,re.M):
            require(dep in mods[:mods.index(m)] or dep.startswith('Mathlib.'),dep)
    return s
def observe(w,live=False):
    a=(w/'Audit.log').read_text('utf8')
    for k in checks:require("'"+k+"' depends on axioms:" in a,k)
    r=dict(lean=lock['version'],lock=sha(root/'lean-lock.json'),sources=sources(),probes=checks,audit=sha(w/'Audit.log'))
    for m in ['Replay','ReplayPeel']:r[m]=report(m,w,live)
    if live:
        for m in mods+['Replay','ReplayPeel','Audit']:
            require(sha(w/(m+'.lean'))==sha(src(m)),m+' source mismatch')
        for m in mods:require(not (w/(m+'.log')).read_bytes(),m+' diagnostics')
        r['objects']={k:sha(w/(k+'.olean')) for k in mods}
    return r
def free():
    if os.name!='nt':return 1000000
    z=(ctypes.c_ulonglong*8)();z[0]=64
    require(ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(z)),'memory')
    return z[2]//1048576
def run(w,conf):
    cfg=json.loads(conf.read_text('utf-8-sig'))
    exe=Path(cfg['lean']);require(sha(exe)==lock['tool'],'Lean executable')
    w.mkdir(parents=True,exist_ok=False)
    env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=os.pathsep.join(map(str,[w,*cfg['packages']])),TEMP=str(w),TMP=str(w),TMPDIR=str(w),PATH=str(exe.parent)+os.pathsep+os.environ['PATH'])
    for k in ['LEAN_OPTIONS','LEAN_OPTS','LEAN_ABORT_ON_PANIC','LEAN_SRC_PATH','LEAN_SYSROOT']:env.pop(k,None)
    require(subprocess.check_output([exe,'--version'],env=env,cwd=w,text=True).strip()==lock['version'],'version')
    start=sources()
    for m in mods+['Audit','Replay','ReplayPeel']:
        print('checking',m,flush=True)
        f=src(m)
        shutil.copyfile(f,w/f.name)
        rep=m.startswith('Replay')
        opt=['--run',f.name] if rep else ['-o',m+'.olean',f.name]
        fname=w/(m+('.stdout' if rep else '.log'))
        ferr=w/(m+'.stderr')
        while free()<(7900 if rep else 4200):time.sleep(5)
        with fname.open('wb') as out,ferr.open('wb') as err:
            p=subprocess.Popen([exe,'-j1','-s131072','-DwarningAsError=true','-DElab.async=false',*opt],cwd=w,env=env,stdout=out,stderr=err)
            while p.poll() is None:
                if free()<1600:p.terminate();p.wait();raise MemoryError(m)
                time.sleep(.5)
        require(p.returncode==0 and ferr.stat().st_size==0,m+' exit or stderr')
    receipt=observe(w,True)
    require(start==receipt['sources'],'changed')
    (w/'receipt.json').write_text(json.dumps(receipt,indent=1),encoding='utf8')
    return receipt
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--fresh',type=Path)
    p.add_argument('--config',type=Path,default=cfgpath)
    a=p.parse_args()
    if a.fresh:r=run(a.fresh.resolve(),a.config)
    else:
        w=root/'evidence';r=observe(w)
        prior=json.loads((w/'receipt.json').read_bytes())
        require(all(prior[k]==v for k,v in r.items()),'receipt')
    for m in ['Replay','ReplayPeel']:print('PASS',m,r[m]['declarations'],r[m]['theorems'],r[m]['axioms'])
