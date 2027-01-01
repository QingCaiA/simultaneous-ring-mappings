"""Independent finite checker. Standard library only. No imports of the search or matching code."""
from pathlib import Path
import json,hashlib,sys
ROOT=Path(__file__).resolve().parent
def check(b,*msg):
    if not b:raise AssertionError(msg)
def sha(x):return hashlib.sha256(x).hexdigest()
def canonical(x):return json.dumps(x,separators=(',',':')).encode()
def arithmetic(q):
    if q==27:
        # Convolution and polynomial long division by 2 + 2Z + Z^3 over F3.
        def poly(n):return [n//(3**i)%3 for i in range(3)]
        def reduce(v):
            while len(v)>3:
                a=v[-1]
                for j,c in enumerate((2,2,0,1)):v[len(v)-4+j]-=a*c
                check(v.pop()==0)
            return sum((x%3)*3**i for i,x in enumerate(v))
        def product(a,b):
            v=[0]*5
            for i,u in enumerate(poly(a)):
                for j,w in enumerate(poly(b)):v[i+j]+=u*w
            return reduce(v)
        def plus(a,b):return reduce([x+y for x,y in zip(poly(a),poly(b))])
        check(all((x**3-x-1)%3 for x in range(3)))
    else:
        check(q in (7,19,23,31,43,47,59));product=lambda a,b:a*b%q;plus=lambda a,b:(a+b)%q
    C=range(q)
    A=[[plus(a,b) for b in C] for a in C]
    P=[[product(a,b) for b in C] for a in C]
    for x in C:
        check(A[x][0]==x and P[x][1]==x and 0 in A[x] and (x==0 or 1 in P[x]))
        for y in C:
            check(A[x][y]==A[y][x] and P[x][y]==P[y][x])
            for z in C:
                check(A[x][A[y][z]]==A[A[x][y]][z] and P[x][P[y][z]]==P[P[x][y]][z]
                      and P[x][A[y][z]]==A[P[x][y]][P[x][z]])
    return A,P

