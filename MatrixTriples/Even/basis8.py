"""Read the CSV as matrices in (1,beta), change to (1,theta) with theta=beta+6,
and recompute the Lean witness directly using the parameters of Quad.frame.
Uses ordinary matrices from verify8, without importing construct or consulting cover8.
"""
from verify8 import I, O, K, M, m, scale, mul, add, inv, det, read
def power(A,k):
    x=I
    for _ in range(k):x=mul(x,A)
    return x
def bar(A):return power(A,8)
def main():
    delta=5
    assert all(m(x,x)^x!=delta for x in K)
    t=M[delta].index(1)
    # Change of basis has columns 1 and theta=beta+6.
    B=(1,6,0,1)
    assert inv(B)==B
    def change(X):return mul(mul(B,X),B)
    def elt(a,b):return (a,m(delta,b),b,a^b)
    def get(r):return scale(r,I)
    def pair(X):
        x,y,z,w=X
        c=y^m(delta,z);b=w^x
        return elt(x^c,b),elt(c,z^b)
    H=(1,1,0,1)
    def encode(a,b):return add(a,mul(b,H))
    u=elt(1^t,t)
    w=scale(t,u)
    c=1^m(t,t)
    k=M[t^1].index(1)
    assert change(u)==(4,2,2,6)
    assert mul(u,bar(u))==I and add(u,bar(u))==get(t)
    counts=[0]*6
    for row in read("rows8.csv"):
        X=change(row[:4]);a,b=pair(X)
        assert encode(a,b)==X
        if b==O:
            Y=scale(t,X)
            counts[0]+=1
        else:
            # On this multiplication field det is the norm, sqrt(n)=n^4.
            n=det(b)
            r=m(m(n,n),m(n,n))
            assert r and get(m(r,r))==mul(b,bar(b))
            z=scale(M[r].index(1),a)
            y=add(I,scale(c,add(I,z))) if bar(z)==z else z
            if z==O:j,l,v=1,1,bar(power(u,4))
            elif z==I:j,l,v=2,c,bar(power(u,2))
            elif z==u:j,l,v=3,c,power(u,2)
            elif z==w:j,l,v=4,c,bar(power(u,4))
            else:j,l,v=5,k,I
            counts[j]+=1
            Y=encode(scale(m(r,l),y),mul(b,scale(l,v)))
        assert change(Y)==row[4:8]
    assert counts==[64,63,63,63,63,3780]
    print("theta=beta+6, delta=5, t=2. All 4096 rows agree after changing basis.")
    print("fixed, zero-label, one-label, u-label, w-label, ordinary:",counts)
if __name__=='__main__':
    if not __debug__:raise RuntimeError("run with assertions")
    main()
