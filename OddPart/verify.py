"""Verify the partial permutation on M2(F17) and enumerate a small Hall test."""
from pathlib import Path
from collections import Counter
import json,itertools
p=17
root=Path(__file__).resolve().parent
cert=root/'outer17.json'
def require(ok,reason):
    if not ok: raise ValueError(reason)
def encode(t):
    x=0
    for a in t:x=x*p+a%p
    return x
def decode(x):
    require(isinstance(x,int) and 0<=x<p**4,"matrix code")
    return x//p**3,x//p**2%p,x//p%p,x%p
def adj(x):
    a,b,c,d=x
    return d,(-b)%p,(-c)%p,a
def det(x):return (x[0]*x[3]-x[1]*x[2])%p
def tr(x):return (x[0]+x[3])%p
def mul(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return ((a*e+b*g)%p,(a*f+b*h)%p,(c*e+d*g)%p,(c*f+d*h)%p)
def sqtr(x):return tr(mul(x,x))
def plus(x,y):return tuple((a+b)%p for a,b in zip(x,y))
def verify(path):
    data=json.loads(Path(path).read_text(encoding='utf8'))
    require(data['q']==17 and len(data['fixed'])==16 and
            len(data['rank'])==len(data['bridge'])==2592,"sizes")
    allM=set(itertools.product(range(p),repeat=4))
    zero=(0,0,0,0)
    sigma={}
    for kind,items in (('fixed',[(a,a) for a in [0]+data['fixed']]),
                     ('rank',data['rank']),('bridge',data['bridge'])):
        for a,b in items:
            x,z=decode(a),decode(b)
            require(x not in sigma and z not in sigma and ((a==b)==(kind=='fixed')),"domain")
            sigma[x]=z
            sigma[z]=x
            for i,j in [(x,z),(z,x)]:
                f=adj(j)
                u,s=mul(i,f),plus(i,f)
                if kind=='rank':
                    require(i!=zero and u!=zero and det(i)==det(f)==det(u)==0 and det(s)!=0,"rank")
                elif kind=='bridge':
                    require(det(i)*det(f)*det(u)!=0 and s!=zero and det(s)==0,"bridge")
                else:
                    require(u==adj(u) and s==adj(s) and (i==zero or det(i)!=0),"fixed")
    A,F,P,D=set(),set(),set(),set()
    for x in allM:
        if x not in sigma:continue
        z=sigma[x]
        require(sigma[z]==x,"involution")
        y=adj(z)
        v,w=mul(x,y),plus(x,y)
        for pool,item in [(A,x),(F,y),(P,v),(D,w)]:
            require(item not in pool,"collision")
            pool.add(item)
    I=allM-A
    P1=allM-P
    D1=allM-D
    require(len(A)==10385 and len(I)==73136,"sizes outer")
    require(all(det(x) for x in I|P1|D1),"singular residual")
    require(all(x!=adj(x) and adj(x) in pool for pool in [P1,D1] for x in pool),"pairing")
    PP={x for x in P1 if x<adj(x)}
    DD={x for x in D1 if x<adj(x)}
    require(len(I)==2*len(PP)==2*len(DD),"residual size")
    def dprod(pool):
        r=1
        for i in pool:r=(r*det(i))%p
        return r
    require(dprod(I)==dprod(PP),"det product")
    lin=[sum(map(tr,I))%p,sum(map(tr,DD))%p]
    quad=[sum(map(sqtr,I))%p,2*sum(map(tr,PP))%p,sum(map(sqtr,DD))%p]
    require(lin[0]==lin[1] and sum(quad[:2])%p==quad[2],"trace")
    require(sum(det(x)==0 and x!=zero and det(plus(x,adj(z)))!=0 for x,z in sigma.items())==5184,"cross")
    def bydet(pool):
        C=Counter(map(det,pool))
        return [C[i] for i in range(1,p)]
    print('p=17 all_checked',len(allM),'outer input,F,P,D',tuple(map(len,[A,F,P,D])),'cross',5184)
    print('residual I,P_pairs,D_pairs',tuple(map(len,[I,PP,DD])),'det products',dprod(I),dprod(PP))
    print('tr(I),tr(D_pairs)',lin,'Q(I),2tr(P_pairs),Q(D_pairs)',quad)
    for key,pool in [('I',I),('P_pairs',PP),('D_pairs',DD)]:print('det counts',key,bydet(pool))
def test():
    # Four main rows, five targets. Check all possible menu systems for b=1,2
    # up to row order. New rows here each have only their one guaranteed neighbour.
    T=range(32)
    n=int.bit_count
    total=positive=ties=0
    for rows in itertools.combinations_with_replacement(T,4):
        deg=[sum(bool(x&w) for x in rows) for w in T]
        for b in (1,2):
            if any(deg[w]<2*b for w in T if n(w)==b): continue
            best=max(n(w)-deg[w] for w in T if n(w)<=2*b)
            blocks=[w for w in T if n(w)<=b and n(w)-deg[w]==best]
            require(blocks,"no small maximizer")
            total+=1
            positive+=best>0
            ties+=len(blocks)>1
            for w in blocks:
                require(all(deg[u]+n(w&u)>=n(u) for u in T if n(u)<=b),"repair")
    print("Hall test qualifying (main multiset,b)",total,"positive",positive,"ties",ties)
if __name__=='__main__':
    verify(cert)
    test()
