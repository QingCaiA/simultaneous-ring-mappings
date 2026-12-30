"""Clean, serial, offline verification. Requires the pinned Lean 4.19.0 installation.
The config is a JSON object with 'lean' (lean.exe) and 'packages' (external LEAN_PATH roots).
The output directory must not already exist. No project oleans are reused.
"""
from pathlib import Path
import os, sys, ctypes, subprocess, argparse, re, hashlib, json, shutil, tempfile, time

root=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument('--config',type=Path,default=Path('lean-config.json'))
parser.add_argument('--out',type=Path,required=True)
parser.add_argument('--work',type=Path,default=root.parent/'work')
a=parser.parse_args()
cfg=json.loads(a.config.read_bytes())
exe=Path(cfg['lean']).resolve()
lock=json.loads((root/'lock.json').read_bytes())
mods=lock['modules']
out=a.out.resolve()
out.mkdir(exist_ok=False,parents=True)
a.work.mkdir(exist_ok=True,parents=True)
def check(b,m):
    if not b:raise RuntimeError(m)
def sha(p):
    with open(p,'rb') as f:
        h=hashlib.sha256()
        for x in iter(lambda:f.read(1<<20),b''):h.update(x)
        return h.hexdigest()
def save(p,data):
    p.write_text(json.dumps(data,indent=1,ensure_ascii=False)+'\n',encoding='utf8')
def src(m):
    return (root if m=='Replay' else root/'Lean')/(m+'.lean')
def inputs():
    return {str(p.relative_to(root).as_posix()):sha(p) for p in
            [*(src(m) for m in [*mods,'Replay']),root/'lock.json',root/'verify.py']}
def tool():
    return {k:sha(exe.parent.parent/k) for k in lock['tool']}
def free():
    if os.name!='nt':return 1000000
    z=(ctypes.c_ulonglong*8)();z[0]=64
    check(ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(z)),'memory')
    return z[2]//1048576
def dependencies(paths):
    return {m:sha(p) for m,p in paths.items()}
check(set(p.stem for p in (root/'Lean').glob('*.lean'))==set(mods),'project modules')
check(sha(src('Original'))==lock['original'],'original statement')
check(tool()==lock['tool'] and sha(exe)==lock['tool']['bin/lean.exe'],'toolchain')
record=dict(inputs=inputs(),tool=lock['tool'],objects={},calls=[])
e=dict(os.environ,LEAN_NUM_THREADS='1',PATH=str(exe.parent)+os.pathsep+os.environ['PATH'])
for k in ['LEAN_OPTIONS','LEAN_OPTS','LEAN_ABORT_ON_PANIC','LEAN_SRC_PATH','LEAN_SYSROOT']:e.pop(k,None)
opts=['-j1','-s131072','-DwarningAsError=true','-DElab.async=false']
def run(tag,cmd):
    print(tag,flush=True)
    t=time.monotonic()
    while free()<4800:
        if time.monotonic()-t>1200:raise MemoryError('headroom')
        time.sleep(5)
    stdout=out/(tag+'.stdout')
    stderr=out/(tag+'.stderr')
    with stdout.open('wb') as f,stderr.open('wb') as g:
        p=subprocess.Popen([str(exe),*cmd],cwd=w,env=e,stdout=f,stderr=g,stdin=subprocess.DEVNULL)
        avail=free()
        while p.poll() is None:
            avail=min(avail,free())
            if avail<1950 or time.monotonic()-t>1800:
                p.terminate();p.wait();raise RuntimeError(tag+' memory or time limit')
            time.sleep(.35)
    record['calls'].append(dict(tag=tag,cmd=cmd,exit=p.returncode,stdout=sha(stdout),stderr=sha(stderr),
        seconds=round(time.monotonic()-t,2),minFreeMiB=avail))
    save(out/'receipt.json',record)
    s=stdout.read_text(encoding='utf8')
    msg='\n'.join(line for line in s.splitlines() if not line.startswith(('IMPORT\t','AX ','THEOREM ','DECL ')))
    check(p.returncode==0 and not stderr.stat().st_size and
          not re.search(r'error:|warning:|panic|uncaught|exception|sorry|failed|mismatch',msg,re.I),
          tag+' '+msg[-1300:]+' '+stderr.read_text(encoding='utf8')[-450:])
    return s
probes="""Singer.exact_statement Singer.homogeneous_classification Singer.joint Singer.simultaneous
Singer.even_iff Singer.scalar_iff Singer.Endpoint.no_two Singer.Endpoint.tables
Singer.Quad.three Singer.Quad.homogeneous Singer.Quad.field_rule Singer.Quad.conjugate
Singer.Quad.mat_mul Singer.Quad.mat_add Singer.Quad.mat_inj Singer.Quad.mat_unmat
Singer.Quad.norm_ne Singer.exists_suitable Singer.Frame.criterion Singer.Frame.column_test
Singer.Frame.natural Singer.Frame.mul_rule Singer.Frame.add_rule Singer.Frame.rad_inj
Singer.Frame.column_bij Singer.Frame.valid Singer.Frame.ordinary Singer.Frame.one_row
Singer.Frame.zero_row Singer.Frame.u_row Singer.Frame.w_row Singer.Frame.base_trace
Singer.Frame.base_inj Singer.Frame.y_inj Singer.Frame.sum_inj Singer.Frame.prod_inj""".split()
defs="""Simultaneous.HasBoth Singer.M Singer.Suitable Singer.elt Singer.Quad.mat Singer.Quad.coord
Singer.Quad.solution Singer.Quad.frame Singer.Quad.bar Singer.Frame.mulPair Singer.Frame.addPair
Singer.Frame.Compatible Singer.Frame.Tests Singer.Frame.tag Singer.Frame.mag Singer.Frame.rad
Singer.Frame.column Singer.Frame.F Singer.Frame.Valid Singer.Frame.Hit Singer.Frame.row
Singer.Frame.prodLabel Singer.Frame.sumLabel Singer.Frame.y Singer.Frame.base Singer.Frame.mix
Singer.Frame.line Singer.Frame.k Singer.Frame.c Singer.Frame.w Singer.Frame.j""".split()
audit='import Accepted\nopen Function\n'+''.join('#check '+n+'\n#print axioms '+n+'\n' for n in probes)
audit+=''.join('#print '+d+'\n' for d in defs)
audit+="""
example (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    Simultaneous.HasBoth (Matrix (Fin 2) (Fin 2) K) ↔ 2 < Fintype.card K :=
  Singer.exact_statement K
example (K : Type*) [Field K] [Fintype K] [CharP K 2] (big : 2 < Fintype.card K) :
    ∃ F : Matrix (Fin 2) (Fin 2) K → Matrix (Fin 2) (Fin 2) K,
       Bijective F ∧ Bijective (fun X => X * F X) ∧ Bijective (fun X => X + F X) := by
  obtain ⟨F,f,s,p⟩ := (Singer.exact_statement K).mpr big
  exact ⟨F,f,p,s⟩
example (K : Type*) [Field K] [Fintype K] [CharP K 2] (h : Fintype.card K = 8) :
    Simultaneous.HasBoth (Matrix (Fin 2) (Fin 2) K) :=
  (Singer.exact_statement K).mpr (by rw [h]; decide)
example (K : Type*) [Field K] [Fintype K] :
    (∃ F : Matrix (Fin 2) (Fin 2) K → Matrix (Fin 2) (Fin 2) K,
       (∀ (k : K) X, F (k • X) = k • F X) ∧ Bijective F ∧
       Bijective (fun X => X + F X) ∧ Bijective (fun X => X * F X)) ↔
       CharP K 2 ∧ 2 < Fintype.card K := Singer.homogeneous_classification K
"""
with tempfile.TemporaryDirectory(dir=a.work.resolve(),prefix='lean_singer_fresh_') as temp:
    w=Path(temp)
    check(not list(w.iterdir()),'not empty')
    e.update(LEAN_PATH=os.pathsep.join([temp,*cfg['packages']]),TEMP=temp,TMP=temp,TMPDIR=temp)
    record['version']=run('version',['--version']).strip()
    check(record['version']==lock['version'],'version')
    for m in mods:
        text=src(m).read_text(encoding='utf8')
        check(not re.search(r'\b(unsafe|partial|axiom|admit|sorry|sorryAx|native_decide|ofReduce\w*|implemented_by|skipKernelTC|run_tac|run_cmd|extern|trustCompiler|initialize|opaque)\b|#(?:eval|run)',text),m+' scan')
        for i in re.findall('^import +([A-Za-z0-9_.]+)',text,re.M):
            check(i in record['objects'] or i.startswith('Mathlib.'),m+' import '+i)
        shutil.copyfile(src(m),w/src(m).name)
        check(sha(w/src(m).name)==record['inputs']['Lean/'+m+'.lean'],m+' source')
        z=run(m,opts+['-o',m+'.olean',m+'.lean'])
        for line in z.splitlines():
            check('depends on axioms:' in line or 'does not depend on any axioms' in line,m+' '+line)
        record['objects'][m]=sha(w/(m+'.olean'))
    (out/'Audit.lean').write_text(audit,encoding='utf8')
    shutil.copyfile(out/'Audit.lean',w/'Audit.lean')
    z=run('Audit',opts+['Audit.lean'])
    for n in probes:
        check("'"+n+"' depends on axioms:" in z or "'"+n+"' does not depend on any axioms" in z,n)
    shutil.copyfile(src('Replay'),w/'Replay.lean')
    check(sha(w/'Replay.lean')==record['inputs']['Replay.lean'],'replay source')
    r=run('Replay',opts+['--run','Replay.lean'])
    paths=dict(re.findall(r'^IMPORT\t([^\t]+)\t(.+)$',r,re.M))
    check(len(paths)==len(re.findall(r'^IMPORT\t',r,re.M)) and dependencies(paths)==lock['external'],'external')
    check(not any(Path(p).resolve().is_relative_to(w) for p in paths.values()),'project in base')
    batches={m:int(c) for m,c in re.findall(r'^BATCH (\w+) (\d+)$',r,re.M)}
    check(list(batches)==mods and all(batches.values()),'order')
    ax=re.findall(r'^AX (\w+) (.+?) #\[([^\]]*)\]$',r,re.M)
    union=sorted({x.strip() for _,_,s in ax for x in s.split(',') if x.strip()})
    check(union==['Classical.choice','Quot.sound','propext'],'axioms')
    check(all(batches[m]==sum(k==m for k,n,s in ax) for m in batches),'per module')
    names={n for _,n,_ in ax}
    check(len(names)==sum(batches.values())==len(ax) and set(probes)<=names,'names')
    check(not re.search(r'^DUPLICATE',r,re.M),'duplicate')
    counts=re.findall(r'^AXIOMS (\d+) declarations, (\d+) visited, union (.+)$',r,re.M)
    check(len(counts)==2 and counts[0][:2]==counts[1][:2] and int(counts[0][0])==len(ax),'traversal')
    nt=len(re.findall(r'^THEOREM ',r,re.M))
    check(r.rstrip().endswith(f'PASS kernel replay: {len(mods)} modules, {len(ax)} declarations, {nt} theorems'),'replay')
    check(tool()==record['tool'] and inputs()==record['inputs'],'input drift')
    check({m:sha(w/(m+'.olean')) for m in mods}==record['objects'],'object drift')
    record.update(modules=batches,declarations=len(ax),theorems=nt,axioms=union,visited=int(counts[0][1]),
                  external=len(paths),probes=probes,passed=True)
    save(out/'receipt.json',record)
    print('PASS',len(mods),len(ax),nt,len(paths),union)
