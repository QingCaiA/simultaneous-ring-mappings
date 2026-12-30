"""Recompute the published successful branches from the local blocks and diagonal quotas.
Supply paths to the compiled lift and cover programs. Only standard-library Python is needed."""
from pathlib import Path
import subprocess,sys,json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from rebuild import *
def getlift(E,pat):
    X,Y,Z=map(set,verify(E))
    opts=[];names=[];slots={}
    def col(c):
        if c not in slots:slots[c]=len(slots)
        return slots[c]
    needs=[r[-1] for r in pat]
    for i,((a,d),(u,w),same,_) in enumerate(pat):
        for j,k in product(Q,repeat=2):
            x,y=e(a,j,0,d),e(u,k,0,w)
            if x in X or y in X or (a==u and d==w and (j!=k if same else j>=k)):continue
            p,s=P(x,y),S(x,y)
            if p in Y or s in Z or ((x==y)!=(p==J[p])) or ((x==y)!=(s==J[s])):continue
            r=[i]+[len(pat)+col(z) for z in dict.fromkeys([x,y,pt[p]+3000,pt[s]+6000])]
            opts.append(r);names.append((x,y))
    require(len(slots)==sum(n*(3 if same else 4) for _,_,same,n in pat),'slot count')
    return needs+[1]*len(slots),opts,names
def lift(E,pat,seed=123,limit=30000,reps=1):
    quota,opts,names=getlift(E,pat)
    n=sum(r[-1] for r in pat)
    data=' '.join(map(str,[seed,limit,reps,len(quota),len(opts),n,*quota]))+'\n'+''.join(' '.join(map(str,[len(r)]+r))+'\n' for r in opts)
    a=subprocess.run([sys.argv[1]],input=data,text=True,check=True,capture_output=True).stdout.splitlines()
    print(a[0],flush=True)
    if a[0].startswith('YES'):
        pairs=[names[int(i)] for i in a[1].split()]
        require(len(pairs)==n,'pair count')
        verify(E+expand_pairs(pairs))
        return pairs

def search(i):
    name=('seeds.json','seeds7.json')[i]
    z=read(name)
    E=start(z)
    pat=read('search/patterns.json')[i]
    pairs=lift(E,pat,seed=[2526,32167][i],limit=[15000,20000][i],reps=[5,8][i])
    require(pairs is not None,'lift limit')
    core=E+expand_pairs(pairs)
    require([list(x) for x in pairs]==z['upper'],'lift mismatch')
    data=str(len(core))+'\n'+''.join('%d %d\n'%(x,y) for x,y in core)
    args=[['32918','18000','85'],['745283','16000','180']][i]
    out=subprocess.run([sys.argv[2],*args],input=data,text=True,capture_output=True,check=True).stdout.splitlines()
    j=next(k for k,h in enumerate(out) if h.startswith('SUCCESS'))
    print(name,out[0],out[j])
    tail=[list(map(int,h.split())) for h in out[j+1:]]
    require(tail==z['orbits'],'cover mismatch')
    z['orbits']=tail
    z['upper']=pairs
    info,f=inspect(z)
    require(f==read(('witness2401.json','total7.json')[i]),'function mismatch')
    print('verified',info['paired_rows'])
if __name__=='__main__':
    if len(sys.argv)!=3:raise SystemExit('supply paths to lift and cover executables')
    for j in [0,1]:search(j)
