"""Generate paired-orbit certificates from scratch. Python 3.11 and a C compiler.
The search budgets have no bearing on the validity of the output certificates.
"""
from pathlib import Path
import argparse,ctypes as ct,os,sys,json,subprocess,time
root=Path(__file__).resolve().parent
def require(ok,reason):
    if not ok:raise ValueError(reason)
def arr(x):
    if not hasattr(x,'__len__'):x=list(x)
    return (ct.c_int*len(x))(*x)
def library(q,dest):
    dest.mkdir(parents=True,exist_ok=True)
    src=root/'cover.c'
    args=['-O3',f'-DQFIELD={q}']
    if os.name=='nt':
        cfg=Path('lean-config.json')
        bin=Path(os.environ.get('CLANG_BIN','') or Path(json.loads(cfg.read_text('utf-8-sig'))['lean']).parent)
        dll=dest/f'cover{q}.dll'
        subprocess.run([str(bin/'clang.exe'),'-target','x86_64-pc-windows-msvc','-c',*args,'-ffreestanding','-o','cover.obj',str(src)],cwd=dest,check=True)
        subprocess.run([str(bin/'lld.exe'),'-flavor','link','/dll','/noentry','/nodefaultlib','/out:'+dll.name,'cover.obj'],cwd=dest,check=True)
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
    require(q%4==3 and q>=7 and all(q%a for a in range(2,int(q**.5)+1)),'prime')
    H=sorted({a*a%q for a in range(1,q)})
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
def inv(a):return pow(a,-1,q)
def J(x):a,b,c,d=mat(x);return num(d,-b,-c,a)
def mul(x,y):a,b,c,d=mat(x);e,f,g,k=mat(y);return num(a*e+b*g,a*f+b*k,c*e+d*g,c*f+d*k)
def det(x):a,b,c,d=mat(x);return (a*d-b*c)%q
def tr(x):return (x//q**3+x%q)%q
def third():
    for h in H:
        for l in H:
            R=-(1+l)*inv(l*(h+l))%q
            if R not in H:continue
            a=2*(1+l*l)*inv(l)%q;b=8*h*(1+l)*inv(h+l)%q
            c=2*h*(1+l)**2*(h*h+l*l)*inv(l*(h+l)**2)%q
            roots=[i for i in H if (a*i*i-b*i+c)%q==0]
            if len(roots)!=2:continue
            for u,w in [roots,roots[::-1]]:
                yield h,w*inv(u)%q,l,u
def core(h,t,l,u):
    sq={a*a%q:a for a in H}
    I=num(1,0,0,1)
    if u:
        R=-(1+l)*inv(l*(h+l))%q
        r=sq[R];d=-inv(l)%q;v=sq[h*l*l*R%q]
    else:
        r=inv(h);w=(1+t)*inv(1-t)%q
        e=next(j for j in H if j not in (1,r,t,inv(t)) and w*inv(j*j-1)%q in H)
        l=e*h%q;d=(e*e-1)*inv((l-1)**2)%q;v=sq[w*inv(d)%q]
    A=num(r,0,0,-r);B=num(0,1,d,0);C=num(0,-v,v*d,0)
    T=(add(add(I,C),scale(add(B,scale(A,-1)),l)) if u else add(I,add(scale(A,l),scale(B,1-l))))
    xx=[mul(R,T) for R in (A,B,I,C)]
    rows=list(zip(xx,xx[1:]+[scale(xx[0],h)]))
    s=[add(x,J(y)) for x,y in rows];U,V=(s[1],scale(s[3],inv(u))) if u else (s[2],s[3])
    x=scale(add(V,scale(J(U),-1)),inv(t-1))
    z=J(add(J(U),scale(x,-1)))
    require(not det(x) and not det(z),'singular')
    rows.extend([(x,z),(z,scale(x,t))])
    for i in (1,-1):
        w=next(num(a,1,a*(i-a)-i,i-a) for a in range(q) if orb[num(a,1,a*(i-a)-i,i-a)] not in {orb[j] for j,k in rows})
        rows.append((w,w))
    for col in ([x for x,z in rows],[z for x,z in rows],[add(x,J(z)) for x,z in rows],[mul(x,J(z)) for x,z in rows]):
        require(all(col) and len(set(orb[x] for x in col))==8,'core')
    return rows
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
def generate(lib,params,tail,rs,ps,ts,budget,tries):
    c=core(*params)
    r,sr=search(lib,c,1,rs,150000,6)
    if not r:return
    a=prefix(lib,c+r,tail,ps)
    b,sb=search(lib,c+r+a,0,ts,budget,tries)
    if b:
        u,su=upper(lib,c+r+a+b,ts,budget,tries)
        if u:return dict(q=q,params=params,tail=tail,seeds=[rs,ps,ts],budget=budget,tries=tries,stats=[sr,sb,su],core=c,pairs=r+a+b+u)
def upper(lib,rows,seed,budget,tries):
    X,P,S=free(rows,0);stat=(ct.c_int*8)();out=(ct.c_int*(3*len(P)))()
    require(all(mat(x)[2]==0 for x in X+P+S),'upper')
    res=lib.search(3,len(X),len(P),len(S),*arrays(X,P,S),out,stat,budget,seed,tries)
    print('upper',len(P),res,stat[:],flush=True)
    require(res>=0,'capacity')
    return (decode(out) if res else None),stat[:]
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--q',type=int,default=19);p.add_argument('--i',type=int,default=0)
    p.add_argument('--dest',type=Path,required=True)
    p.add_argument('--pair',nargs=2,type=int);p.add_argument('--tail',type=int,default=1450)
    p.add_argument('--seeds',nargs=3,type=int,default=[1,1,1])
    p.add_argument('--budget',type=int,default=25000);p.add_argument('--tries',type=int,default=3)
    a=p.parse_args();setup(a.q)
    params=(*a.pair,0,0) if a.pair else list(third())[a.i]
    d=a.dest.resolve();lib=library(q,d);print(q,params,flush=True)
    ans=generate(lib,params,a.tail,*a.seeds,a.budget,a.tries)
    if not ans:raise SystemExit(1)
    (d/'found.json').write_text(json.dumps(ans),encoding='utf8')
if __name__=='__main__':main()
