"""Regenerate both simultaneous crossing optima from the eight core arrows.
Use --compare for equality with the certificates. Requires local C compilation.
"""
import argparse,ctypes as ct,json,os,sys
from pathlib import Path
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent))
import construct as c
from construct import M,N,X,H,Z,O,sc,unit,times,J,plus,key,arr,require

def nil(x):return (x[0]+x[3])%11==0

def rank_core(t):
    c.params[4,t]=(1,4,5,(1,5,3,2),5 if t==3 else 9,1)
    return c.core_rows(4,t)

def cover_rank(dll,core,seed):
    used={O[a] for a,b in core}
    xx=[x for x in X if not unit(x) and O[x] not in used]
    pp=sorted({key(x) for x in X if not unit(x)}-{key(times(x,J(z))) for x,z in core})
    S={key(x) for x in X}-{key(plus(x,J(z))) for x,z in core}
    P={j:i+286 for i,j in enumerate(pp)}
    sl={};rows=[];nums=[]
    for i,x in enumerate(xx):
        for j in range(i+1,len(xx)):
            w=xx[j]; m=times(x,J(w))
            if m==Z or key(m) not in P:continue
            for a in H:
                z=sc(w,a); y=plus(x,J(z))
                if y==Z or key(y) not in S or nil(x)+nil(z)!=nil(m)+2*unit(y):continue
                l=sl.setdefault(key(y),429+len(sl))
                rows.extend((i,j,P[key(m)],l));nums.append((x,z))
    require((len(nums),len(xx),len(pp),len(sl))==(30880,286,143,263),'rank data')
    lib=ct.CDLL(str(dll))
    pt=ct.POINTER(ct.c_int)
    lib.solve.argtypes=[ct.c_int,ct.c_int,pt,pt,ct.c_int,ct.c_uint,pt]
    lib.solve.restype=ct.c_int
    out=(ct.c_int*500)()
    ans=lib.solve(len(sl)+429,len(nums),arr(rows),out,120000,seed,arr([0]*(429+len(sl))))
    require(ans==1,'rank instance')
    print('rank',seed,out[:2],flush=True)
    return [nums[i] for i in out[2:145]]

def cover_units(dll,core,paired):
    start=core+paired
    banned={O[a] for a,b in start}|{O[b] for a,b in start}
    xx=[x for x in X if O[x] not in banned]
    zz=[sc(x,h) for x in xx for h in H]
    P=sorted({key(x) for x in X}-{key(times(x,J(z))) for x,z in start})
    S=sorted({key(x) for x in X}-{key(plus(x,J(z))) for x,z in start})
    require(len(xx)==2634 and len(P)==len(S)==1317 and all(map(unit,xx)),'remaining')
    def maps(L,n):
        m={i:j+n for j,i in enumerate(L)}
        return arr([m.get(key(x),-1) for x in M])
    sg=[0]*5268+[int(x[2]==0) for x in xx]+[int(X[t][2]==0) for t in P+S]
    args=[arr([N[x] for x in xx]),arr([N[J(z)] for z in zz]),arr([N[z] for z in zz]),
          maps(P,2634),maps(S,3951),arr(sg)]
    lib=ct.CDLL(str(dll))
    lib.solve.argtypes=[ct.POINTER(ct.c_int)]*7+[ct.c_int,ct.c_uint]
    lib.solve.restype=ct.c_int
    out=(ct.c_int*3000)()
    b=lib.solve(*args,out,75000,1)
    require(b==1,'units instance')
    print('units',out[:3],out[2924],flush=True)
    pairs=[[out[3+2*j],out[4+2*j]] for j in range(1317)]
    return dict(seed=1,rows=out[0],steps=out[2],attempt=out[2924],
                core=[[N[x],N[z]] for x,z in core],
                pairs=[[N[x],N[z]] for x,z in paired]+pairs)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--scratch',type=Path,required=True)
    p.add_argument('--bin',type=Path)
    p.add_argument('--compare',action='store_true')
    args=p.parse_args()
    out=args.scratch.resolve()
    if os.name=='nt' and not args.bin:raise SystemExit('supply --bin')
    out.mkdir(parents=True,exist_ok=False)
    c.root=root
    rank_dll=c.compile_solver(out,'rank',args.bin)
    unit_dll=c.compile_solver(out,'upper',args.bin)
    for t,name in ((3,'seeds.json'),(4,'second.json')):
        core=rank_core(t)
        paired=cover_rank(rank_dll,core,2 if t==3 else 1)
        ans=cover_units(unit_dll,core,paired)
        (out/name).write_text(json.dumps(ans),encoding='utf8')
        if args.compare:
            require(ans==json.loads((root/name).read_bytes()),name)
            print('PASS',name,flush=True)

