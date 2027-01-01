"""Independent verification of projective-line sign templates. Python 3.10+."""
from itertools import combinations, product
from pathlib import Path
import json
from collections import Counter

def require(ok,*args):
    if not ok:
        raise ValueError(args)

def pair(i,j,s):
    return min(i,j),max(i,j),s if i!=j else 0

def check():
    data=json.loads((Path(__file__).parent/'data'/'templates.json').read_bytes())
    signs=(1,-1)
    C=range(4)
    targetX=set(product(C,C,signs))
    targetP={pair(*a) for a in targetX}
    expected=set()
    for u,v in product(signs,repeat=2):
        expected.add((u,v,0,1,1,1,0))
        for a,b in product(signs,repeat=2):
            expected.add((u,v,1,a,b,a*b,0))
            for f in signs:
                expected.add((u,v,2,a,b,-a*b*u*v,f))
    types=Counter()
    for head,rows in data['inside']:
        expected.remove(tuple(head))
        u,v,kind,a,b,g,f=head
        det=dict(zip(combinations(C,2),[1,1,1,-1,-u,v]))
        def D(i,j):
            return det[i,j] if i<j else -det[j,i]
        X,P,S=set(targetX),set(targetP),set(targetP)
        if kind==1:
            X.remove((0,0,a));X.remove((1,1,b));P.remove((0,1,g))
        if kind==2:
            X.remove((0,1,a));X.remove((2,3,b));P.remove((0,2,g));S.remove((0,1,f))
        for row in rows:
            x,y,p,s=row
            require(x[0]==y[0]=='x' and p[0]=='p',row)
            i,j,A=x[1:]
            r,l,B=y[1:]
            X.remove((i,j,A)); X.remove((r,l,B))
            require(tuple(p[1:])==pair(i,r,A*B),row)
            P.remove(tuple(p[1:]))
            if i==j and r==l:
                require(i!=r and s is None,row)
                types['i']+=1
                continue
            require(s is not None and s[0]=='s',row)
            M=tuple(s[1:])
            S.remove(M)
            if i==j:
                require(i==r and i!=l and i in M[:2] and M[2]==B,row)
                k=next(t for t in M[:2] if t!=i)
                require(k!=l and A==-B*D(k,l)*D(k,i)*D(i,l),row)
                types['ii']+=1
            elif i==l:
                require(j==r and M[:2]==pair(i,j,1)[:2],row)
                types['iii']+=1
            else:
                require(j==r and l!=j and j in M[:2],row)
                if M[2]==0:
                    require(M[:2]==(j,j) and A==-B,row)
                else:
                    k=next(t for t in M[:2] if t!=j)
                    require(k not in (i,j,l),row)
                    t=M[2]*D(i,l)*D(j,k)
                    require(A==t*D(k,l)*D(j,i) and B==t*D(i,k)*D(j,l),row)
                types['iv']+=1
        require(not X and not P,head)
    require(not expected)
    expected=set(product(signs,repeat=6))
    for sig,rows in data['stars']:
        expected.remove(tuple(sig))
        det=dict(zip(combinations(C,2),sig))
        def D(i,j):
            return det[i,j] if i<j else -det[j,i]
        unfilled=[set(product(C,signs)) for _ in range(4)]
        for i,l,k,A,B,Cs in rows:
            for col,item in zip(unfilled,[(i,A),(l,B),(i,A*B),(k,Cs)]):
                col.remove(item)
            if i==l:
                require(k==i)
            else:
                require(k not in (i,l) and A==Cs*D(k,l)*D(i,l) and B==Cs*D(i,k)*D(i,l))
        require(not any(unfilled))
    require(not expected)
    print("PASS: 52 inside templates, 64 star templates, inside row counts",dict(types))
if __name__=='__main__':
    check()
