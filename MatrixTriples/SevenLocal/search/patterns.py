"""Optional: recover the two diagonal multiplicity patterns with OR-Tools 9.14.6206.
Use Python 3.11, single worker. Solver versions can select different solutions."""
import sys,os,json
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from rebuild import *
from collections import defaultdict
from itertools import combinations_with_replacement
def xt(x):return v[x][2]
def high(x):return xt(x)==0
def typeOf(x):return v[x][0],v[x][3]
def ty(x):return tuple(sorted(typeOf(x)))
os.environ['OMP_NUM_THREADS']='1'
os.environ['OPENBLAS_NUM_THREADS']='1'

from ortools.sat.python import cp_model
def key(a,d):return tuple(sorted((a%7,d%7)))
def pattern(E,k=7,cap=4,tmax=12,seed=1,detail=False,exact=None):
    m=cp_model.CpModel()
    io=[list(product(K,repeat=2)),list(combinations_with_replacement(K,2)),list(combinations_with_replacement(Q,2))]
    pa=verify(E)
    taken=[Counter((ty if j else typeOf)(x) for x in X if high(x)) for j,X in enumerate(pa)]
    used=[{z:(1 if z[0]==z[1] or taken[j][z] else m.new_bool_var('')) for z in t} for j,t in enumerate(io)]
    if exact:
        for j,d in enumerate(exact):
            for z in io[j]:m.add(used[j][z]==int(z in d))
    m.add(sum(used[1].values())==7+k)
    U=defaultdict(list)
    sols=[]
    for x,y in combinations_with_replacement(io[0],2):
        a,d=x;u,w=y
        p=key(a*w,d*u);r=key(a+w,d+u)
        if taken[1][p]==14:continue
        z=m.new_int_var(0,min(cap,3 if p[0]==p[1] or r[0]==r[1] else 7),'')
        U[0,x].append(z);U[0,y].append(z)
        U[1,p].append(2*z);U[2,r].append(2*z)
        sols.append((x,y,0,z))
        if x==y and sum(x)%7:
            z=m.new_bool_var('')
            U[0,x].append(z);U[1,p].append(z);U[2,r].append(z);U[3,p].append(z);U[4,r].append(z)
            sols.append((x,y,1,z))
    for i in K:
        m.add(sum(U[3,(i,i)])==int(e(i,0,0,i) not in pa[1]));m.add(sum(U[4,(i,i)])==int(e(i,0,0,i) not in pa[2]))
    for j,t in enumerate(io):
        for z in t:m.add(sum(U[j,z])+taken[j][z]==used[j][z]*(7 if j==0 or z[0]==z[1] else 14))
    def trace(j):
        occ={(O if j==0 else B)[x] for x in pa[j]}
        return sum(T[x] for x in R if (O if j==0 else B)[x]==x and xt(x) and x not in occ)+sum((1-used[j][z])*sum(z) for z in io[j] if z[0]!=z[1])+(sum(a for a,d in set((u,0) for u in K)-set(taken[0]))+sum(b for a,b in set((0,u) for u in K)-set(taken[0])) if not j else 0)
    m.add(trace(0)-trace(2)==7*m.new_int_var(-400,400,''))
    def quad(j):
        occ={(O if j==0 else B)[x] for x in pa[j]}
        z0=sum((2*T[x] if j==1 else 2*D[x]-T[x]**2) for x in R if (O if j==0 else B)[x]==x and x not in F and x not in occ)
        return z0-sum(used[j][z]*(2*sum(z) if j==1 else -z[0]**2-z[1]**2) for z in io[j] if z[0]!=z[1] and not taken[j][z])
    m.add(quad(1)+quad(2)-quad(0)==7*m.new_int_var(-4000,4000,''))
    sr=cp_model.CpSolver()
    sr.parameters.max_time_in_seconds=tmax
    sr.parameters.num_search_workers=1
    sr.parameters.random_seed=seed
    sr.parameters.log_search_progress=detail
    status=sr.solve(m)
    print('CP',k,cap,seed,sr.status_name(status),round(sr.wall_time,2),flush=True)
    if status in (cp_model.FEASIBLE,cp_model.OPTIMAL):
        return [(x,y,i,sr.value(z)) for x,y,i,z in sols if sr.value(z)]

if __name__=='__main__':
    for j,(name,k,seed) in enumerate([('seeds.json',7,6),('seeds7.json',9,40)]):
        answer=pattern(start(read(name)),k,5,tmax=60,seed=seed)
        require(json.loads(json.dumps(answer))==read('search/patterns.json')[j],name+' pattern')
        print('same pattern',name)
