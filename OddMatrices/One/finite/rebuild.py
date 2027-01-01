"""Rebuild the positive certificate using a local C compiler and Python 3.
Search for scalar orbits of index four.
This file is not used by the independent verifier.
"""
from pathlib import Path
import argparse,ctypes as ct,os,json,subprocess,shutil,tempfile,threading
from concurrent.futures import ThreadPoolExecutor
from verify import check
root=Path(__file__).resolve().parent
def require(ok,reason):
    if not ok:raise ValueError(reason)
def arr(x):
    if not hasattr(x,'__len__'):x=list(x)
    return (ct.c_int*len(x))(*x)
def library(q,dest):
    src=root/'cover.c'
    args=['-O3',f'-DQFIELD={q}']
    if os.name=='nt':
        clang=shutil.which('clang.exe')
        clang_bin=os.environ.get('CLANG_BIN')
        if not clang_bin and clang:clang_bin=str(Path(clang).parent)
        if not clang_bin:
            raise RuntimeError('Set CLANG_BIN to the directory containing clang.exe and lld.exe')
        tool=Path(clang_bin).resolve()
        dll=dest/f'cover{q}.dll'
        subprocess.run([str(tool/'clang.exe'),'-target','x86_64-pc-windows-msvc','-c',*args,'-ffreestanding','-o','cover.obj',str(src)],cwd=dest,check=True)
        subprocess.run([str(tool/'lld.exe'),'-flavor','link','/dll','/noentry','/nodefaultlib','/out:'+dll.name,'cover.obj'],cwd=dest,check=True)
    else:
        dll=dest/f'cover{q}.so'
        subprocess.run(['cc',*args,'-fPIC','-shared',str(src),'-o',str(dll)],cwd=dest,check=True)
    lib=ct.CDLL(str(dll))
    i=ct.c_int;p=ct.POINTER(i)
    lib.search.argtypes=[i]*4+[p]*8+[i,ct.c_uint,i]
    lib.prefix.argtypes=[i]+[p]*7+[i,ct.c_uint]
    lib.prefix.restype=lib.search.restype=i
    return lib
def setup(order):
    global q,m,H,N,rep,orb,key,keys
    q=order
    require(q%8==5 and q>=7 and all(q%a for a in range(2,int(q**.5)+1)),'prime')
    H=sorted({a**4%q for a in range(1,q)})
    m=len(H);N=q**4
    rep=[];orb=[0]*N
    for i in range(1,N):
        if orb[i]:continue
        rep.append(i)
        for h in H:orb[scale(i,h)]=i
    key=[min(orb[x],orb[J(x)]) for x in range(N)]
    keys=sorted(set(key)-{0})
def mat(x):return x//q**3,x//q**2%q,x//q%q,x%q
def num(a,b,c,d):return ((a%q*q+b%q)*q+c%q)*q+d%q
def scale(x,h):a,b,c,d=mat(x);return num(h*a,h*b,h*c,h*d)
def add(x,y):a,b,c,d=mat(x);e,f,g,k=mat(y);return num(a+e,b+f,c+g,d+k)

def J(x):a,b,c,d=mat(x);return num(d,-b,-c,a)
def mul(x,y):a,b,c,d=mat(x);e,f,g,k=mat(y);return num(a*e+b*g,a*f+b*k,c*e+d*g,c*f+d*k)
def det(x):a,b,c,d=mat(x);return (a*d-b*c)%q
def tr(x):return (x//q**3+x%q)%q

def free(rows,mode):
    used={orb[x] for r in rows for x in r}
    pp={key[mul(x,J(y))] for x,y in rows}
    ss={key[add(x,J(y))] for x,y in rows}
    X=[x for x in rep if x not in used and bool(det(x))==(not mode)]
    P=[x for x in keys if x not in pp and bool(det(x))==(not mode)]
    S=[x for x in keys if x not in ss and (mode!=1 or not det(x) or not tr(x))]
    require(len(X)==2*len(P) and (mode or len(P)==len(S)),'resources')
    return X,P,S
def arrays(X,P,S):
    def ids(v):
        d=dict(zip(v,range(len(v))))
        return arr([d.get(k,-1) for k in key])
    return arr(X),arr(P),arr(S),arr(H),ids(P),ids(S)
def decode(out):return [(x,scale(y,h)) for x,y,h in zip(out[::3],out[1::3],out[2::3])]
def search(lib,rows,mode,seed,budget,tries):
    X,P,S=free(rows,mode);stat=(ct.c_int*8)();out=(ct.c_int*(3*len(P)))()
    res=lib.search(mode,len(X),len(P),len(S),*arrays(X,P,S),out,stat,budget,seed,tries)
    print('stage',mode,len(P),res,'rows depth steps attempts outside degree',stat[:],flush=True)
    require(res>=0,'capacity')
    return (decode(out[:3*res]) if res else None),stat[:]
def prefix(lib,rows,tail,seed):
    X,P,S=free(rows,0);k=len(P)-tail;out=(ct.c_int*(3*k))()
    res=lib.prefix(len(X),*arrays(X,P,S),out,k,seed)
    require(res==1,'prefix')
    return decode(out)

def fixed():
    classes=sorted({min(x*h%q for h in H) for x in range(1,q)})
    return [(num(0,1,-i,i),)*2 for i in classes]
def solve13(lib):
    c=fixed()
    r,_=search(lib,c,1,1,10000,12)
    require(r,'rank one')
    a=prefix(lib,c+r,1150,79)
    b,_=search(lib,c+r+a,0,79,1500,1)
    require(b,'outside')
    X,P,S=free(c+r+a+b,0)
    require(all(mat(x)[2]==0 for x in X+P+S),'not upper triangular')
    stat=(ct.c_int*8)()
    out=(ct.c_int*(3*len(P)))()
    res=lib.search(5,len(X),len(P),len(S),*arrays(X,P,S),out,stat,1500,79,300)
    require(res==len(P),'upper triangular')
    return dict(q=q,H=H,fixed=[x for x,y in c],pairs=r+a+b+decode(out))

def subtract(free_sets,pairs):
    X,P,S=map(set,free_sets)
    for x,z in pairs:
        X.remove(orb[x]);X.remove(orb[z])
        P.remove(key[mul(x,J(z))]);S.remove(key[add(x,J(z))])
    return tuple(map(sorted,(X,P,S)))

def rank29(lib,c):
    def line(x,y):
        return x*pow(y,-1,q)%q if y else q
    def lines(i):
        a,b,c,d=mat(i)
        return frozenset((line(a,c) if a or c else line(b,d),line(-b,a) if a or b else line(-d,c)))
    X,P,S=free(c,1)
    resources=[[(x,lines(x)) for x in group if not det(x)] for group in (X,P,S)]
    extra=[x for x in S if det(x)]
    ids=(ct.c_int*N)(*([-1]*N))
    def mark(col,keys,reset=False):
        for i,k in enumerate(keys):
            for h in H:
                col[scale(k,h)]=col[scale(J(k),h)]=-1 if reset else i
    sums=(ct.c_int*N)(*([-1]*N))
    def restricted(choices,include,seed):
        x,p,s=([x for x,y in g if y in choices] for g in resources)
        if include:s+=extra
        stat=(ct.c_int*8)()
        out=(ct.c_int*(3*len(p)))()
        mark(ids,p);mark(sums,s)
        res=lib.search(1,len(x),len(p),len(s),arr(x),arr(p),arr(s),arr(H),ids,sums,out,stat,2000,seed,1000)
        mark(ids,p,True);mark(sums,s,True)
        require(res==len(p),'rank block')
        r=decode(out)
        if include:
            for i,j in r:
                v=add(i,J(j))
                if det(v):extra.remove(key[v])
        return r
    pairs=[]
    L=[29, 21, 19, 14, 27, 24, 1, 18, 2, 6, 10, 23, 20, 15, 4, 28, 12, 7, 0, 3, 8, 17, 22, 5, 26, 11, 9, 25, 13, 16]
    for i in range(0,q+1,6):
        g=L[i:i+6]
        pairs+=restricted({frozenset((u,v)) for u in g for v in g},True,1+i)
        for j in range(i):
            pairs+=restricted({frozenset((u,L[j])) for u in g},False,j+1)
    return pairs

def solve29(lib):
    def greedy(free_sets,tail,upper=False):
        X,P,S=free_sets
        k=len(P)-tail;out=(ct.c_int*(3*k))()
        res=lib.prefix(len(X),*arrays(X,P,S),out,-k if upper else k,1)
        require(res==1,'prefix')
        return decode(out)
    def cover(free_sets,mode,budget,retry):
        X,P,S=free_sets
        stat=(ct.c_int*8)();out=(ct.c_int*(3*len(P)))()
        res=lib.search(mode,len(X),len(P),len(S),*arrays(X,P,S),out,stat,budget,1,retry)
        print('stage',mode,len(P),res,stat[:],flush=True)
        require(res>0,'cover')
        return decode(out[:3*res])
    c=fixed()
    r=rank29(lib,c)
    remaining=free(c+r,0)
    a=greedy(remaining,4600)
    remaining=subtract(remaining,a)
    b=cover(remaining,6,4300,12)
    remaining=subtract(remaining,b)
    require(all(mat(x)[2]==0 for layer in remaining for x in layer),'not upper triangular')
    u=greedy(remaining,650,True)
    v=cover(subtract(remaining,u),5,1800,100)
    require(not any(subtract(remaining,u+v)),'unfinished')
    return dict(q=q,H=H,fixed=[x for x,y in c],pairs=r+a+b+u+v)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--q',type=int,choices=(13,29),default=13)
    p.add_argument('--dest',type=Path,required=True)
    a=p.parse_args();setup(a.q)
    d=a.dest.resolve()
    d.mkdir(parents=True,exist_ok=True)
    lib=library(q,Path(tempfile.mkdtemp(dir=d)))
    if q==13:
        data=solve13(lib)
    else:
        threading.stack_size(16000000)
        with ThreadPoolExecutor(max_workers=1) as pool:
            data=pool.submit(solve29,lib).result()
    print(check(data))
    path=d/f'rebuilt{q}.json'
    path.write_text(json.dumps(data),encoding='utf8')
    print('same as shipped',json.loads((root/f'found{q}.json').read_text(encoding='utf8'))==json.loads(path.read_text(encoding='utf8')))
if __name__=='__main__':main()
