"""Direct proof by enumeration. Python 3.10+ standard library. No search or previous data."""
from pathlib import Path
from itertools import product
from collections import Counter
import json, csv, sys, re
from io import StringIO
base=Path(__file__).resolve().parent
def require(condition,description):
    if not condition: raise ValueError(description)
def read(name):return json.loads((base/name).read_bytes())
def flat(a):return a[0]+a[1]
def enc(a):
    n=0
    for v in flat(a):n=7*n+v
    return n
def dec(i):
    a,b=divmod(i,49)
    return (divmod(a,7),divmod(b,7))
def add(a,b):return tuple(tuple((x+y)%7 for x,y in zip(r,s)) for r,s in zip(a,b))
def mul(a,b):
    return tuple(tuple(sum(x*y for x,y in zip(r,c))%7 for c in zip(*b)) for r in a)
def neg(a):return tuple(tuple(-x%7 for x in r) for r in a)
def J(a):
    ((x,y),(z,w))=a
    return ((w,-y%7),(-z%7,x))
def tr(a):return (a[0][0]+a[1][1])%7
def det(a):return (a[0][0]*a[1][1]-a[1][0]*a[0][1])%7
def rank(a):return 2 if det(a) else int(any(flat(a)))
def turn(x,t):
    return mul(mul(((1,t),(0,1)),x),((1,(-t)%7),(0,1)))
def statement(second=False):
    idx=list(range(2401))
    domain=list(product(product(range(7),repeat=2),repeat=2))
    require([dec(x) for x in idx]==domain and list(map(enc,domain))==idx,'base 7 coding')
    table=read('total7.json' if second else 'witness2401.json')
    require(all(type(i) is int for i in table) and sorted(table)==idx,'F not a permutation')
    F=dict(zip(domain,map(dec,table)))
    P={x:mul(x,F[x]) for x in domain}
    H={x:add(x,F[x]) for x in domain}
    s={x:J(F[x]) for x in domain}
    columns=[F,P,H]
    require(all(set(c.values())==set(domain) for c in columns),'image check')
    require(all(rank(x)==rank(F[x])==rank(P[x]) for x in domain),'rank layers')
    cycles=[]
    seen=set()
    for x in domain:
        if x in seen:continue
        u=x;cycle=[]
        while u not in seen:
            cycle.append(enc(u));seen.add(u);u=s[u]
        require(x==u,'cycle closure')
        cycles.append(cycle)
    large=[c for c in cycles if len(c)>2]
    expected=[[444,476,592],[492,984,531,836]] if second else [[43,2065,637,295],[56,91,344,349]]
    require(large==expected,'exception cycles')
    fixed=[(enc(x),det(x),tr(x)) for x in domain if x==s[x] and rank(x)]
    require(all(sorted(v[i] for v in fixed)==[j for j in range(1,7) if not second or j!=4] for i in [1,2]),'fixed')
    exc={k:[enc(x) for x in domain if rank(x)==k and s[s[x]]!=x] for k in range(3)}
    require([len(exc[i]) for i in range(3)]==([0,0,7] if second else [0,4,4]),'exceptions')
    if not second:
        a,b,c,d=map(dec,large[1])
        require(P[c]==neg(P[a]) and P[d]==neg(P[b]) and mul(P[a],P[b])==neg(mul(P[b],P[a])),'anticommutation')
        require({J(H[dec(i)]) for i in large[1]}=={H[dec(i)] for i in large[0]},'cross-rank sum match')
    else:
        require(P[dec(492)]==H[dec(836)]==((4,0),(0,4)),'scalar exceptions')
        for col in (P,H):
            vs={col[dec(j)] for j in exc[2]}
            require({J(x) for x in vs}==vs,'adjugate closure')
    seeds=read('seeds7.json' if second else 'seeds.json')
    rebuilt={}
    def put(x,y):
        require(x not in rebuilt,'duplicate input')
        rebuilt[x]=y
    def pair(x,y):
        put(x,y)
        if x!=y:put(y,x)
    for cycle in seeds['cycles']:
        for i,j in zip(cycle,cycle[1:]+cycle[:1]):put(dec(i),dec(j))
    pair(dec(seeds['zero']),dec(seeds['zero']))
    for group in (['local','three','upper'] if second else ['units','singular','three','upper']):
        for x,y in seeds[group]:pair(dec(x),dec(y))
    core=set(rebuilt)
    require(len(core)==(259 if second else 245),'core size')
    def orb(x):return min(enc(turn(x,t)) for t in range(7))
    def both(x):return min(orb(x),orb(J(x)))
    tail=[x for x in domain if x not in core]
    reps=[set(map(g,c)) for g,c in [(orb,tail),(both,map(P.get,tail)),(both,map(H.get,tail))]]
    require([len(c) for c in reps]==([306,153,153] if second else [308,154,154]),'residual orbits')
    used=[set(),set(),set()]
    for i,j in seeds['orbits']:
        x,y=dec(i),dec(j)
        for group,r in enumerate(([orb(x),orb(y)],[both(P[x])],[both(H[x])])):
            for u in r:
                require(u not in used[group],'orbit overlap')
                used[group].add(u)
        for t in range(7):pair(turn(x,t),turn(y,t))
    require(used==reps and rebuilt==s,'seed expansion')
    packed=(base/'Lean'/('Second.lean' if second else 'Data7.lean')).read_text(encoding='utf8')
    for name,col in zip(['dataF','backF','backP','backS'],[F,F,P,H]):
        data=int(re.search('def '+name+r' : ℕ := (0x[0-9a-f]+)',packed)[1],16)
        z=col if name=='dataF' else {b:a for a,b in col.items()}
        for x in domain:
            require(data%4096==enc(z[x]),name+' at '+str(enc(x)))
            data//=4096
        require(data==0,'trailing data')
    dest=StringIO()
    writer=csv.writer(dest,lineterminator='\n')
    writer.writerow(['X','F','XF','X+F','s','s2','rankX','rankSum','exception','block']+
                    [t+k for t in ['x','f','p','h'] for k in ['11','12','21','22']])
    for x in domain:
        writer.writerow([enc(a) for a in (x,F[x],P[x],H[x],s[x],s[s[x]])]+[rank(x),rank(H[x]),int(s[s[x]]!=x),'core' if x in core else 'orbit']+list(flat(x)+flat(F[x])+flat(P[x])+flat(H[x])))
    raw=dest.getvalue()
    dst=base/('rows7.csv' if second else 'rows.csv')
    if '--write' in sys.argv:dst.write_bytes(raw.encode())
    require(dst.read_text(encoding='utf8')==raw,'row expansion')
    def scale(x):return add(x,x)
    return dict(columns=[len(set(c.values())) for c in columns],fixed=fixed,exceptions=exc,
       cycle_lengths=dict(Counter(map(len,cycles))),directed=large,
       strata=[[sum(rank(x)==i and rank(H[x])==j for x in domain) for j in range(3)] for i in range(3)],
       core=len(core),residual_orbits=[len(v) for v in reps],
       breaks_shear=sum(turn(F[x],1)!=F[turn(x,1)] for x in domain),
       breaks_scale2=sum(scale(F[x])!=F[scale(x)] for x in domain),packed_checks=4*len(idx),passed=True)
if __name__=='__main__':print(json.dumps(dict(four=statement(),seven=statement(True)),indent=1))
