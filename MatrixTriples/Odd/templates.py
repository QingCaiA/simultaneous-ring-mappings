"""Construct small, field-independent certificates for the projective line partition.
Signs are +/-1. x is directed, p and s unordered; loops in p,s forget the sign.
Each block is solved jointly; the resulting arrays are rechecked separately.
"""
import json
from pathlib import Path

from itertools import product,permutations,combinations

def inside(U,V,kind,alpha,beta,gamma,forbid=None):
    # points 0,1,2,3 = infinity,0,1,t with columns (1,0),(0,1),(1,1),(t,1)
    tab={(0,1):1,(0,2):1,(0,3):1,(1,2):-1,(1,3):-U,(2,3):V}
    def D(i,j):return tab[i,j] if i<j else -tab[j,i]
    L=range(4);sign=(1,-1)
    def X(i,j,u):return ('x',i,j,u)
    def P(i,j,u):return ('p',min(i,j),max(i,j),u if i!=j else 0)
    def S(i,j,u):return ('s',min(i,j),max(i,j),u if i!=j else 0)
    need={X(i,j,u) for i,j,u in product(L,L,sign)}|{P(i,j,u) for i,j,u in product(L,L,sign)}
    used=set()
    if kind==1:used={X(0,0,alpha),X(1,1,beta),P(0,1,alpha*beta)}
    if kind==2:used={X(0,1,alpha),X(2,3,beta),P(0,2,gamma)}
    if forbid:used.add(S(*forbid))
    need.difference_update(used)
    rows=[];menus={j:set() for j in need}
    def add(a,b,c,d=None):
        row=set([a,b,c]+([d] if d else []))
        if row&used:return
        for e in row&need:menus[e].add(len(rows))
        rows.append((row,[a,b,c,d]))
    for i,j in combinations(L,2):
        for a,b in product(sign,sign):add(X(i,i,a),X(j,j,b),P(i,j,a*b))
    for i,l,k in permutations(L,3):
        for b in sign:
            a=-b*D(k,l)*D(k,i)*D(i,l)
            add(X(i,i,a),X(i,l,b),P(i,i,0),S(i,k,b))
    for i,j in permutations(L,2):
        for a,b,c in product(sign,repeat=3):add(X(i,j,a),X(j,i,b),P(i,j,a*b),S(i,j,c))
    for i,j,l in permutations(L,3):
        for a in sign:add(X(i,j,a),X(j,l,-a),P(i,j,-1),S(j,j,0))
    for i,j,l,k in permutations(L):
        for c in sign:
            a=c*D(k,l)*D(j,i)*D(i,l)*D(j,k)
            b=c*D(i,k)*D(j,l)*D(i,l)*D(j,k)
            add(X(i,j,a),X(j,l,b),P(i,j,a*b),S(j,k,c))
    bans={}
    for k,(r,_) in enumerate(rows):
        for j in r:bans.setdefault(j,set()).add(k)
    conflict=[set.union(*(bans[j] for j in r)) for r,_ in rows]
    def dfs(need,valid):
        if not need:return []
        a=min((menus[j]&valid for j in sorted(need)),key=len)
        for k in sorted(a):
            terms,desc=rows[k]
            rest=dfs(need-terms,valid-conflict[k])
            if rest is not None:return [desc]+rest
    return dfs(need,set(range(len(rows))))

def solve(rows,n):
    menus=[set() for _ in range(n)]
    for i,row in enumerate(rows):
        for e in row[0]:menus[e].add(i)
    def dfs(need,valid):
        if not need:return []
        a=min((menus[j]&valid for j in need),key=len)
        for k in sorted(a):
            terms,desc=rows[k]
            rest=dfs(need-set(terms),valid-set.union(*(menus[j] for j in terms)))
            if rest is not None:return [desc]+rest
    return dfs(set(range(n)),set(range(len(rows))))
def star(L,n=4):
    def chi(i,j):return L[i,j] if i<j else -L[j,i]
    def bit(i,u):return 2*i+(u<0)
    rows=[]
    for i,j,k,u,w in product(range(n),range(n),range(n),(-1,1),(-1,1)):
        if i==j:
            if k!=i:continue
            vv=(-1,1)
        elif k in [i,j]:continue
        else:
            if u!=w*chi(k,j)*chi(i,j):continue
            vv=[w*chi(i,k)*chi(i,j)]
        for v in vv:
            rows.append(([bit(i,u),2*n+bit(j,v),4*n+bit(i,u*v),6*n+bit(k,w)],(i,j,k,u,v,w)))
    return solve(rows,8*n)

def cases():
    inside_data=[];stars=[]
    for U,V in product((1,-1),repeat=2):
        for kind in range(3):
            alphas=[(1,1)] if not kind else product((1,-1),repeat=2)
            for a,b in alphas:
                g=-a*b*U*V if kind==2 else a*b
                for f in ([1,-1] if kind==2 else [0]):
                    ret=inside(U,V,kind,a,b,g,(0,1,f) if f else None)
                    if not ret:raise ValueError('inside')
                    inside_data.append([[U,V,kind,a,b,g,f],ret])
    for sig in product((1,-1),repeat=6):
        ret=star(dict(zip(combinations(range(4),2),sig)))
        if not ret:raise ValueError('star')
        stars.append([sig,ret])
    return dict(inside=inside_data,stars=stars)
if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('--out',type=Path)
    opt=p.parse_args()
    t=cases()
    if opt.out:opt.out.write_text(json.dumps(t,separators=(',',':')),encoding='utf8')
    elif json.loads(json.dumps(t))!=json.loads(Path(__file__).with_name('templates.json').read_bytes()):raise ValueError('mismatch')
    print('PASS',len(t['inside']),len(t['stars']))
