"""Regenerate the ten direct seed sets from small parameters without reading solutions.
Loads one small C program at a time. All compilation is in --scratch, a new directory.
On Windows use --bin for the directory containing clang.exe and lld.exe.
Run without --compare to operate with no JSON input.
"""
from itertools import product
from pathlib import Path
import argparse,ctypes as ct,json,os,subprocess,sys

root=Path(__file__).resolve().parent
M=list(product(range(11),repeat=4));N={x:i for i,x in enumerate(M)}
H=(1,3,4,5,9);Z=M[0]
X=[x for x in M[1:] if next(u for u in x if u) in (1,10)]
def unit(x):return bool((x[0]*x[3]-x[1]*x[2])%11)
def sc(x,h):return tuple(c*h%11 for c in x)
def plus(x,y):return tuple((a+b)%11 for a,b in zip(x,y))
def times(x,y):
    a,b,c,d=x;e,f,g,h=y
    return ((a*e+b*g)%11,(a*f+b*h)%11,(c*e+d*g)%11,(c*f+d*h)%11)
def J(x):return (x[3],-x[1]%11,-x[2]%11,x[0])
O={sc(x,h):i for i,x in enumerate(X) for h in H}
def key(x):return min(O[x],O[J(x)]) if x!=Z else -1
def require(ok,label):
    if not ok:raise ValueError(label)
def arr(L):return (ct.c_int*len(L))(*L)

# (h,t) -> (r,d,v,T,b,seed). One branch uses the original single DFS.
params={
 (5,4):(1,1,1,(1,10,9,9),1,7),
 (1,3):(1,2,3,(10,2,7,3),3,3),
 (1,5):(1,4,4,(1,2,3,5),1,3),
 (3,3):(1,2,1,(1,9,4,8),3,3),
 (3,4):(1,2,1,(1,9,4,8),1,1),
 (3,5):(1,3,1,(1,6,2,10),5,3),
 (3,9):(1,3,1,(10,5,9,1),1,2),
 (5,3):(1,2,3,(1,2,7,8),3,3),
 (5,5):(1,1,1,(10,1,2,4),1,3),
 (5,9):(1,3,1,(1,5,9,10),1,2)}

def core_rows(h,t):
    a,d,v,w,b,_=params[h,t]
    g=((a,0,0,11-a),(0,1,d,0),(1,0,0,1),(0,11-v,v*d%11,0))
    xs=[times(r,w) for r in g]
    core=list(zip(xs,xs[1:]+[sc(xs[0],h)]))
    S=[plus(x,J(z)) for x,z in core]
    labels={O[s] for s in S}
    u,v=[s for s in S if O[J(s)] not in labels]
    c=pow(t-1,-1,11)
    i=sc(plus(sc(v,b),sc(J(u),-1)),c)
    j=J(sc(plus(sc(J(u),t),sc(v,-b)),c))
    require(not unit(i) and not unit(j) and O[i]!=O[j] and times(i,J(j))!=Z,'rank pair')
    core.extend([(i,j),(j,sc(i,t)),(M[133],M[133]),(M[145],M[145])])
    for col in ([x for x,z in core],[z for x,z in core],[times(x,J(z)) for x,z in core],
                [plus(x,J(z)) for x,z in core]):
        require(Z not in col and len({O[x] for x in col})==8,'core')
    return core

def compile_solver(folder,name,binpath):
    c=root/(name+'.c')
    if os.name=='nt':
        dll=folder/(name+'.dll')
        subprocess.run([str(binpath/'clang.exe'),'-target','x86_64-pc-windows-msvc','-c','-O3',
                        '-ffreestanding','-o',name+'.obj',str(c)],cwd=folder,check=True)
        subprocess.run([str(binpath/'lld.exe'),'-flavor','link','/dll','/noentry','/nodefaultlib',
                        '/out:'+dll.name,name+'.obj'],cwd=folder,check=True)
    else:
        dll=folder/(name+'.so')
        subprocess.run(['cc','-O3','-shared','-fPIC',str(c),'-o',str(dll)],cwd=folder,check=True)
    return dll

def run(dll,h,t):
    main=(h,t)==(5,4)
    core=core_rows(h,t)
    banned={O[a] for a,b in core}
    xx=[x for x in X if O[x] not in banned]
    zz=[sc(x,u) for x in xx for u in H]
    P=sorted({key(x) for x in X}-{key(times(x,J(z))) for x,z in core})
    S=sorted({key(x) for x in X}-{key(plus(x,J(z))) for x,z in core})
    require(len(xx)==2920 and len(P)==len(S)==1460,'resources')
    def maps(L,n):
        m={i:j+n for j,i in enumerate(L)}
        return arr([m.get(key(x),-1) for x in M])
    sg=[int(not unit(x)) for x in xx]+[int(not unit(X[w])) for w in P]+[0]*len(S)
    args=[arr([N[x] for x in xx]),arr([N[J(z)] for z in zz]),arr([N[z] for z in zz]),
          maps(P,2920),maps(S,4380),arr(sg)]
    lib=ct.CDLL(str(dll))
    lib.solve.argtypes=[ct.POINTER(ct.c_int)]*7+[ct.c_int,ct.c_uint]
    lib.solve.restype=ct.c_int
    out=(ct.c_int*3000)()
    seed=params[h,t][-1]
    b=lib.solve(*args,out,200000 if main else 75000,seed)
    require(b==1,('branch status',h,t,b))
    pairs=[[out[3+2*j],out[4+2*j]] for j in range(1460)]
    print('cover',h,t,'rows',out[0],'depth',out[1],'steps',out[2],flush=True)
    result=dict(seed=seed,rows=out[0],core=[[N[x],N[z]] for x,z in core],pairs=pairs)
    if not main:result.update(steps=out[2],attempt=out[2924])
    return result

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--scratch',type=Path,required=True)
    p.add_argument('--bin',type=Path)
    p.add_argument('--compare',action='store_true')
    p.add_argument('--solver',choices=['cover','restart'])
    a=p.parse_args()
    out=a.scratch.resolve()
    if os.name=='nt' and not a.bin:raise SystemExit('supply --bin')
    if not a.solver:
        out.mkdir(parents=True,exist_ok=False)
        for k in ('cover','restart'):
            cmd=[sys.executable,'-B','-X','utf8',str(root/'construct.py'),'--scratch',str(out),'--solver',k]
            if a.bin:cmd.extend(['--bin',str(a.bin.resolve())])
            if a.compare:cmd.append('--compare')
            subprocess.run(cmd,cwd=out,check=True)
    else:
        lib=compile_solver(out,a.solver,a.bin)
        if a.solver=='cover':
            name='seeds.json';result=run(lib,5,4)
        else:
            name='variants.json'
            result={f'{h}-{t}':run(lib,h,t) for h,t in params if (h,t)!=(5,4)}
        (out/name).write_text(json.dumps(result),encoding='utf8')
        if a.compare:
            require(json.loads((root/name).read_bytes())==result,'reconstruction '+name)
            print('PASS',name,flush=True)

