"""Second check for the sharp 4+2 profiles, using two paired sum positions.
If S_i = a*adj(S_j), then L*T is scalar for L = D_i + a*D_j. Hence T is
a nonzero multiple of adj(L). Counts with T modulo H are twice this enumeration.
"""
from itertools import combinations,product
from collections import Counter
import json

H=(1,3,4,5,9);zero=(0,0,0,0);I=(1,0,0,1)
def scale(a,x):return tuple((a*u)%11 for u in x)
def plus(x,y):return tuple((a+b)%11 for a,b in zip(x,y))
def diff(x,y):return plus(x,scale(-1,y))
def tr(x):return (x[0]+x[3])%11
def J(x):return diff(scale(tr(x),I),x)
def mul(x,y):
    return tuple(sum(x[2*i+a]*y[2*a+j] for a in (0,1))%11 for i,j in product([0,1],repeat=2))
def rk(x):return 0 if x==zero else 2 if (x[0]*x[3]-x[1]*x[2])%11 else 1
def key(x):return min(scale(h,x) for h in H)
def closed(col):
    o={key(x) for x in col}
    return len(o)==len(col) and all(x!=J(x) and key(J(x)) in o for x in col)
def run():
    hits=Counter();keep=Counter();origins=Counter();n=0;pairings=0
    for a,d,v,h in product(H,range(1,11),H,H):
        A=(a,0,0,11-a)
        g=[A,(0,1,d,0),I,(0,-v,v*d,0),scale(h,A)]
        D=[diff(x,y) for x,y in zip(g,g[1:])]
        for (i,j),lam in product(combinations(range(4),2),H):
            n+=1
            T=J(plus(D[i],scale(lam,D[j])))
            if T==zero:raise ValueError('basis')
            if rk(T)!=2:continue
            xx=[mul(m,T) for m in g]
            S=[plus(x,J(y)) for x,y in zip(xx,xx[1:])]
            if S[i]!=scale(lam,J(S[j])):continue
            if any(x==J(x) for x in S) or len(set(map(key,S)))!=4:continue
            U,V=[s for k,s in enumerate(S) if k not in (i,j)]
            if key(J(U))==key(V):raise ValueError('closed square')
            P=[mul(x,J(y)) for x,y in zip(xx,xx[1:])]
            if not closed(P):raise ValueError('product')
            pairings+=1
            for t in H[1:]:
                for b in H:
                    z=scale(pow(1-t,-1,11),diff(scale(b,J(V)),scale(t,U)))
                    x=diff(J(U),J(z))
                    if rk(x)!=1 or rk(z)!=1 or key(x)==key(z):continue
                    y=scale(t,x)
                    moreP=[mul(x,J(z)),mul(z,J(y))]
                    if not closed(moreP):continue
                    moreS=[plus(x,J(z)),plus(z,J(y))]
                    if not closed(S+moreS):raise ValueError('sum')
                    hits[h,t]+=2
                    if all(2*(rk(s)==2)+(tr(p)==0)==(tr(u)==0)+(tr(w)==0)
                           for u,w,p,s in zip((x,z),(z,y),moreP,moreS)):
                        keep[h,t]+=2
                        origins[('opposite' if j-i==2 else 'adjacent',int(not tr(x))+int(not tr(z)))]+=2
    return dict(tested=n,paired_mod_H=2*pairings,hits=[[hits[h,t] for t in H[1:]] for h in H],
                sharp=[[keep[h,t] for t in H[1:]] for h in H],types=[[a,b,k] for (a,b),k in origins.items()])
if __name__=='__main__':print(json.dumps(run(),indent=1))

