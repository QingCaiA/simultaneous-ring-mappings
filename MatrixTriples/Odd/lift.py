"""Turn the sign templates into actual rank-one pairs over a prime field.
No search over matchings except for the final distinct representatives among
the trace-zero invertible sums. Field-independent proof in the Chinese note.
"""
import build as b
from build import num,mat,add,scale,J,det,tr,mul,inv,require
from pathlib import Path
import json,itertools,argparse
T=json.loads(Path(__file__).with_name('templates.json').read_bytes())
inside={tuple(k):v for k,v in T['inside']}
stars={tuple(k):v for k,v in T['stars']}
def chi(a):
    require(a%b.q!=0,'zero symbol')
    return 1 if a%b.q in b.H else -1
def det2(u,v):return (u[0]*v[1]-u[1]*v[0])%b.q
def pt(a,c):
    require(a or c,'zero point')
    return (1,0) if not c else (a*inv(c)%b.q,1)
def image(x):
    a,f,c,d=mat(x)
    return pt(a,c) if a or c else pt(f,d)
def project(i,j):
    a,c=i;f,d=j
    return scale(num(-a*d,a*f,-c*d,c*f),inv(det2(j,i)) if i!=j else 1)
def norm(U):
    i,j,k,l=U
    a=det2(k,j)*inv(det2(i,k))%b.q
    p=num(a*i[0],j[0],a*i[1],j[1])
    t=det2(l,j)*inv(det2(i,l)*a)%b.q
    pts=[(1,0),(0,1),(1,1),(t,1)]
    def r(i,j):return scale(mul(mul(p,project(pts[i],pts[j])),J(p)),inv(det(p)))
    for n in range(4):require(image(r(n,n))==U[n],'frame')
    return r,t
def sg(x,y):
    require(b.orb[x] in [b.orb[y],b.orb[scale(y,-1)]],'proportionality')
    return 1 if b.orb[x]==b.orb[y] else -1
def construct(c):
    x,z=c[4];q=b.q
    nil=not tr(x)
    first=[image(x),image(z)] if nil else [image(x),image(J(x)),image(z),image(J(z))]
    require(len(first)==len(set(first)) and bool(tr(x))==bool(tr(z)),'core input lines')
    pts=first+[u for u in [(1,0)]+[(i,1) for i in range(q)] if u not in first]
    groups=[pts[k:k+4] for k in range(0,len(pts),4)]
    pairs=[];menus=[]
    ban={b.key[add(a,J(y))] for a,y in c}
    def row(X,Z,goal):
        candidates={}
        for h in b.H:
            a=scale(Z,h);s=add(X,J(a))
            if s and b.key[s] not in ban and (goal is None or b.key[s]==b.key[goal]):
                candidates[b.key[s]]=(X,a)
        require(candidates,('local scalar',X,Z,goal))
        if goal is None:menus.append(candidates)
        else:
            k=min(candidates);ban.add(k);pairs.append(candidates[k])
    for no,U in enumerate(groups):
        r,t=norm(U)
        A,B=chi(t),chi(1-t)
        if no:kind,a,d,g,f=0,1,1,1,0
        elif nil:kind,a,d,g,f=1,sg(x,r(0,0)),sg(z,r(1,1)),chi(tr(mul(x,J(z)))),0
        else:
            ss=add(c[0][0],J(c[0][1]))
            f=1 if det(ss) else chi(tr(ss))
            if not det(ss):require(b.key[ss]==b.key[scale(r(0,1),f)],'forbidden')
            kind,a,d,g=2,chi(tr(x)),chi(tr(z)),chi(tr(mul(x,J(z))))
        for left,right,p,s in inside[A,B,kind,a,d,g,f]:
            def read(tag):
                _,i,j,h=tag
                return scale(r(i,j),h or 1)
            X,Z=read(left),read(right)
            require(b.key[mul(X,J(Z))]==b.key[read(p)],'inside product')
            row(X,Z,read(s) if s else None)
        for older in groups[:no]:
            for o in older:
                # Coordinates in the frame sending infinity to o.
                t0=next(u for u in pts if u!=o)
                y=[det2(u,t0)*inv(det2(o,u))%q for u in U]
                sig=tuple(chi(y[i]-y[j]) for i,j in itertools.combinations(range(4),2))
                for i,j,k,a,d,w in stars[sig]:
                    X=scale(project(U[i],o),a);Z=scale(project(o,U[j]),d)
                    require(b.key[mul(X,J(Z))]==b.key[scale(project(U[i],o),a*d)],'star product')
                    row(X,Z,scale(project(U[k],o),w))
    owner={}
    def match(i,seen):
        for w in menus[i]:
            if w in seen:continue
            seen.add(w)
            if w not in owner or match(owner[w],seen):
                owner[w]=i;return True
        return False
    for i in range(len(menus)):require(match(i,set()),'Hall')
    pairs.extend(menus[i][w] for w,i in sorted(owner.items()))
    arrows=c+pairs+[(y,x) for x,y in pairs]
    for col in ([x for x,z in arrows],[z for x,z in arrows],[mul(x,J(z)) for x,z in arrows],[add(x,J(z)) for x,z in arrows]):
        require(all(col) and len({b.orb[u] for u in col})==len(arrows),'orbit collision')
    X,P,S=b.free(c+pairs,0)
    ct=sum(not det(a) and bool(det(add(a,J(y)))) for a,y in arrows)
    require(len(pairs)==(q+1)**2-1 and ct==q+1+2*(not nil),'cross count')
    require(sum(not det(j) for j in S)==ct//2-sum(bool(det(a)) and not det(add(a,J(y))) for a,y in c)//2,'debt')
    return pairs
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--q',nargs='+',type=int,default=[19,23])
    a=p.parse_args()
    for q in a.q:
        b.setup(q)
        opts=list(b.third())+[(h,t,0,0) for h in b.H for t in b.H[1:]]
        for pr in opts:construct(b.core(*pr))
        print('PASS',q,'templates lifted',len(opts),'covers')
