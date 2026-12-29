"""Finite search over monomial involutions. A failed test concerns that symmetry alone."""
from itertools import permutations,product
from collections import Counter
import json
def run(q=5):
 if q not in (3,5,7):raise ValueError('tested primes 3,5,7')
 V=list(product(range(q),repeat=4))
 def mul(x,y):
  a,b,c,d=x;e,f,g,h=y
  return ((a*e+b*g)%q,(a*f+b*h)%q,(c*e+d*g)%q,(c*f+d*h)%q)
 def add(x,y):return tuple((a+b)%q for a,b in zip(x,y))
 basis=[tuple(int(j==i) for j in range(4)) for i in range(4)]
 st=Counter();ans=[]
 for perm in permutations(range(4)):
  for scales in product(range(1,q),repeat=4):
   st['tested']+=1
   if any(perm[perm[i]]!=i or scales[i]*scales[perm[i]]%q!=1 for i in range(4)):continue
   st['involutions']+=1
   def J(x):return tuple(x[i]*a%q for i,a in zip(perm,scales))
   if any(J(mul(x,J(y)))!=mul(y,J(x)) for x in basis for y in basis):continue
   assert all(J(add(x,J(y)))==add(y,J(x)) for x in basis for y in basis)
   st['both']+=1
   fixed={x for x in V if J(x)==x}
   sums={add(x,J(x)) for x in V}
   products={mul(x,J(x)) for x in V}
   miss=fixed-products;bad=fixed-sums
   # Fixed outputs would have to come from fixed input orbits if both columns were injective.
   keep=not (miss or bad)
   st['survivors']+=keep
   ans.append(dict(perm=perm,scales=scales,fixed=len(fixed),uncovered_products=len(miss),
       first_uncovered=min(miss) if miss else None,uncovered_sums=len(bad),keep=keep))
 return dict(q=q,statistics=dict(st),maps=ans)
if __name__=='__main__':print(json.dumps(run(),indent=1))
