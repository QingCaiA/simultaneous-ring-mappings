"""Independent support enumeration and proof checks for repair5 and repair6.
Uses Y first, then X, and canonicalizes by the smallest base-11 integer.
The construction library, the matching engine and the C solver are not imported.
"""
import csv,json,hashlib
from collections import Counter, defaultdict
from itertools import product, permutations
from pathlib import Path

folder=Path(__file__).resolve().parent
H=(1,3,4,5,9); R=range(2928); M=range(14641)
def need(b,s):
    if not b:raise ValueError(s)
def digits(n):return (n//1331,n//121%11,n//11%11,n%11)
def pack(x):return sum(z%11*w for z,w in zip(x,[1331,121,11,1],strict=True))
def op(x,y,sign=1):return pack(a+sign*b for a,b in zip(digits(x),digits(y)))
def times(x,y):
    a,b,c,d=digits(x);e,f,g,h=digits(y)
    return pack((a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h))
def unit(x):
    a,b,c,d=digits(x)
    return (a*d-b*c)%11!=0
S={h:[pack(z*h for z in digits(n)) for n in M] for h in H}
key=[min(S[h][n] for h in H) for n in M]
parent=folder/'parent.csv'
need(hashlib.sha256(parent.read_bytes()).hexdigest()=='f3f51ae94de80ce497d519c4a9b1495973c20fbe41eb21276a223b299e6a3c56','baseline digest')
with parent.open(encoding='utf-8-sig') as f:
    table=csv.reader(f);next(table)
    data=[list(map(int,line)) for line in table]
X=[pack(row[:4]) for row in data];Y=[pack(row[4:8]) for row in data]
old=[S[row[8]][y] for row,y in zip(data,Y,strict=True)]
P=[times(x,y) for x,y in zip(X,Y)]
Xid={key[n]:i for i,n in enumerate(X)}
Pid={key[n]:i for i,n in enumerate(P)}
full=set(key)-{0}
need(len(data)==len(full)==2928 and set(Xid)==full==set(Pid)==set(map(key.__getitem__,Y)),'permutations')

def cost(i,j):
    values={}
    for h in H:
        y=S[h][Y[j]];s=op(X[i],y)
        if s:
            l=Xid[key[s]]
            values[l]=min(values.get(l,1),int(old[i]!=y))
    return values
base=[cost(i,i) for i in R]
holes=set(R)-set().union(*base)
need(holes=={2248,2381,2807},'unreachable')

def hits(d):
    # Target a member of H*X[d], while fixing the actual Y[j].
    edges=set()
    for h in H:
        u=S[h][X[d]]
        for j,y in enumerate(Y):
            x=op(u,y,-1)
            if not x or unit(y)!=unit(x):continue
            p=times(x,y)
            if not p:continue
            i=Xid[key[x]];k=Pid[key[p]]
            need(i!=j,'missed orbit')
            edges.add((i,j,k))
    return edges

def search5(E):
    # All three supports have size >=2. Their union can have size <=5 only
    # if some two intersect. Index on any shared entry, not just x = j.
    ix=[defaultdict(set) for _ in E]
    short=[]
    for i,T in enumerate(E):
        short.append([e for e in T if len(set(e))==2])
        for e in T:
            for u in e:ix[i][u].add(e)
    triples=set()
    for a,b,c in ((0,1,2),(0,2,1),(1,2,0)):
        for e in E[a]:
            for f in set().union(*(ix[b][u] for u in e)):
                if e[0]==f[0] or e[1]==f[1] or e[2]==f[2]:continue
                L=set(e+f)
                # If g does not meet L and fits in five, L can have size 2 or 3.
                if len(L)==2:
                    pool=E[c]
                else:
                    pool=set().union(*(ix[c][u] for u in L))
                    if len(L)==3:pool.update(short[c])
                for g in pool:
                    if len(L.union(g))>5:continue
                    if any(g[k] in (e[k],f[k]) for k in range(3)):continue
                    t=[None]*3;t[a]=e;t[b]=f;t[c]=g
                    triples.add(tuple(t))
    need(len(triples)==175 and all(len(set().union(*t))==5 for t in triples),'five-point lower bound')
    solutions=set();raw=0
    for T in triples:
        I,J,K=map(set,zip(*T));L=I|J|K
        for p in permutations(L-K):
            # Assign the missing products before the function orbits.
            i1,i2=sorted(L-I)
            for j1,j2 in permutations(L-J):
                if i1==j1 or i2==j2:continue
                if all(unit(X[i])==unit(Y[j]) and key[times(X[i],Y[j])]==key[P[k]]
                       for i,j,k in ((i1,j1,p[0]),(i2,j2,p[1]))):
                    raw+=1
                    solutions.add(tuple(sorted(T+((i1,j1,p[0]),(i2,j2,p[1])))))
    need(raw==30 and len(solutions)==29,'trade deduplication')
    need(all(all(not unit(X[i]) for i,j,k in L) and any(i!=k for i,j,k in L)
             for L in solutions),'rank/product constraints')
    return solutions,raw,len(triples)

def search6(E):
    # A unit can only use its original Y orbit if the product orbit is fixed.
    singular=[i for i in R if not unit(X[i])]
    out={i:[j for j in singular if i!=j and key[times(X[i],Y[j])]==key[P[i]]] for i in singular}
    sols=set();freq=Counter()
    def fill(assignment,used):
        a=set(assignment);b=set(assignment.values());u=a|b
        if len(u)>6:return
        if len(a)==6:
            need(a==b,'closed')
            sols.add(tuple(sorted((i,j,i) for i,j in assignment.items())))
            return
        if not b-a:raise ValueError('a smaller trade already closed')
        i=min(b-a)
        for j in out[i]:
            if j not in used:fill({**assignment,i:j},used|{j})
    L=[[(i,j) for i,j,k in T if k==i] for T in E]
    for w in product(*L):
        A,B=map(set,zip(*w))
        if len(A)!=3 or len(B)!=3:continue
        freq[len(A|B)]+=1
        fill(dict(w),B)
    need(freq=={5:17,6:783} and len(sols)==127,'six-point classification')
    return sols,freq

def prices(sols,k):
    cert=json.loads((folder/('prices.json' if k==5 else 'prices6.json')).read_bytes())
    seen=set();hist=Counter();obstructions=Counter();best=9999;optimal=[];num=0
    for rec in cert:
        trade=tuple(tuple(t) for t in rec['trade'])
        need(trade in sols and trade not in seen,'unknown or repeated support')
        seen.add(trade)
        menus=base.copy()
        J={i:j for i,j,z in trade}
        for i,j in J.items():menus[i]=cost(i,j)
        if 'hall' in rec:
            D=set(rec['hall']);need(D<=set(R),'Hall domain')
            B=set().union(*(menus[i] for i in D))
            need(len(B)<len(D),'insufficient Hall obstruction')
            obstructions[(len(D),len(B))]+=1
            continue
        v=rec['v']
        need(len(v)==len(R) and all(type(x)==int for x in v),'dual')
        dual=sum(v)+sum(min(c-v[z] for z,c in menu.items()) for menu in menus)
        m={int(i):t for i,t in rec['change'].items()}
        need(dual==len(m)==rec['cost'] and set(m)<=set(R),'price lower bound')
        covered=set()
        for i in R:
            j,h=m.get(i,(i,data[i][8]))
            need(j==J.get(i,i) and h in H and ((i in m)==(S[h][Y[j]]!=old[i])),'choice')
            covered.add(key[op(X[i],S[h][Y[j]])])
        need(covered==full,'primal')
        hist[dual]+=1;num+=1
        if dual<best:best=dual;optimal=[]
        if dual==best:optimal.append(rec['change'])
    need(seen==sols,'incomplete enumeration')
    need(json.loads((folder/f'changes{k}.json').read_bytes()) in optimal,'published changes')
    return dict(candidates=len(seen),feasible=num,minimum=best,rows=5*best,
                cost_histogram=dict(sorted(hist.items())),hall=[[a,b,n] for (a,b),n in sorted(obstructions.items())])

def check():
    E=list(map(hits,sorted(holes)))
    sol,raw,num=search5(E);sol6,freq=search6(E)
    return dict(events=list(map(len,E)),small_triples=num,extensions=raw,
                product_changed=dict(sorted(Counter(sum(i!=k for i,j,k in w) for w in sol).items())),
                free=prices(sol,5),fixed_events=[sum(i==k for i,j,k in T) for T in E],
                fixed_compatible=dict(freq),fixed=prices(sol6,6))

if __name__=='__main__':print(json.dumps(check(),indent=1))

