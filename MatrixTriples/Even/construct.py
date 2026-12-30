"""Construct the four-column cover in L, then expand q=8 to ordinary matrices.
Labels in L have code a+q*b for a+b*w, w²=w+h. K uses binary digits.
No search, random choices, inverse-permutation tables or third-party libraries.
"""
import csv
from itertools import product
from pathlib import Path
out=Path(__file__).resolve().parent

class Quadratic:
    def __init__(self,q):
        self.q=q
        mod={4:7,8:11,16:19,32:37,64:67,128:131,256:283}[q]
        def mul(a,b):
            r=0
            while b:
                if b&1:r^=a
                b>>=1
                a<<=1
                if a&q:a^=mod
            return r
        self.K=K=range(q)
        self.L=range(q*q)
        self.k=[[mul(a,b) for b in K] for a in K]
        self.h=next(i for i in K if i not in {self.k[x][x]^x for x in K})
        self.inv=[0]+[self.k[x].index(1) for x in K[1:]]
        self.sqrt=[next(x for x in K if self.k[x][x]==i) for i in K]
        self.r=[self.sqrt[self.m(z,self.bar(z))] for z in self.L]
        self.U=[x for x in self.L if self.r[x]==1]
        assert len(self.U)==q+1
    def bar(self,x):return x^(x//self.q)
    def m(self,x,y):
        q,k=self.q,self.k
        b,a=divmod(x,q);d,c=divmod(y,q)
        return (k[a][c]^k[k[b][d]][self.h])+q*(k[a][d]^k[b][c]^k[b][d])
    def mat(self,a,b):
        x=a^b
        y=self.m(self.q,x)^b
        return x%self.q,y%self.q,x//self.q,y//self.q
    def cover(self,u):
        M,B,I=self.m,self.bar,self.inv
        t=u^B(u)
        assert self.r[u]==1 and t not in (0,1)
        c=1^M(t,t);j=M(u,u);v4=M(B(j),B(j));w=M(t,u)
        def sigma(z):
            return 1^M(1^t,1^z) if z<self.q else z
        def pi(z):
            if z<self.q:return 1^M(M(c,I[1^c]),1^z)
            return M(1^M(z,z),I[z^B(z)])
        A=[]
        for z in self.L:
            y=1^M(c,1^z) if z<self.q else z
            if z==0:a,v=1,v4
            elif z==1:a,v=c,B(j)
            elif z==u:a,v=c,j
            elif z==w:a,v=c,v4
            else:a,v=I[t^1],1
            f,d=M(a,y),M(a,v)
            e=M(z,d)^B(f)
            assert d and d!=1 and e
            Y=M(f,I[self.r[d]])
            P=M(M(z,f)^B(d),I[self.r[e]])
            S=M(z^f,I[self.r[1^d]])
            assert Y==y and (self.r[z]==1)==(self.r[y]==1)==(self.r[P]==1)
            assert S==sigma({0:1,1:0,u:w,w:u}.get(z,z))
            assert P==pi({0:w,w:0,1:u,u:1}.get(z,z))
            A.append((z,Y,P,S,a,v,f,d))
        for i in range(4):assert sorted(row[i] for row in A)==list(self.L)
        return A
    def expand(self,cover):
        M=self.m
        for a,b in product(self.L,repeat=2):
            if b:
                r=self.r[b]
                z=M(a,self.inv[r])
                _,_,_,_,_,_,f,d=cover[z]
                c,e=M(r,f),M(b,d)
            else:
                z=-1
                c,e=M(2,a),0
            p=M(a,c)^M(b,self.bar(e))
            h=M(a,e)^M(b,self.bar(c))
            yield (*self.mat(a,b),*self.mat(c,e),*self.mat(p,h),*self.mat(a^c,b^e),z)
def save(name,header,rows):
    with (out/name).open('w',encoding='utf8',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(header)
        w.writerows(rows)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('run with assertions')
    for q in [4,8,16,32,64]:
        L=Quadratic(q)
        pars=[u for u in L.U if u^L.bar(u) not in (0,1)]
        assert pars
        for u in pars:L.cover(u)
        print("compressed",q,"h",L.h,"parameters",len(pars),"rows each",q*q,flush=True)
        if q==8:
            assert L.h==1
            A=L.cover(20)
            save("cover8.csv",["z","y","p","s","m","v","c","d"],A)
            R=sorted(L.expand(A))
            for i in [0,4,8,12]:assert len(set(r[i:i+4] for r in R))==4096
            save("rows8.csv",[s+ij for s in "XYPS" for ij in ("00","01","10","11")]+["z"],R)
            print("q=8 u=20 t=2, 4096 rows, X,Y,P,S distinct counts 4096 each")
