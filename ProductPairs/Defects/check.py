from pathlib import Path
import json,itertools,sys
def tables(q,raw):
 V=list(itertools.product(range(q),repeat=4));code={v:i for i,v in enumerate(V)}
 def mat(a,b,c,d):return code[(a%q,b%q,c%q,d%q)]
 def J(i):
  a,b,c,d=V[i];return mat(d,-b,-c,a)
 def mul(i,j):
  a,b,c,d=V[i];u,v,w,x=V[j]
  return mat(a*u+b*w,a*v+b*x,c*u+d*w,c*v+d*x)
 def plus(i,j):return mat(*(a+b for a,b in zip(V[i],V[j])))
 def det(i):
  a,b,c,d=V[i];return (a*d-b*c)%q
 T=list(range(q**4))
 s=list(map(int,raw.split()))
 assert sorted(s)==T and s[0]==0
 f=[J(i) for i in s];p=[mul(i,f[i]) for i in T];h=[plus(i,f[i]) for i in T]
 assert sorted(f)==sorted(p)==T
 bad=[i for i in T if J(f[J(f[i])])!=i]
 assert len(bad)==(0 if q%4==1 else 4) and all(det(i) for i in bad)
 assert all(bool(det(i))==bool(det(f[i]))==bool(det(p[i])) for i in T)
 print(q,len(T),len(set(f)),len(set(p)),len(set(h)),bad,len([i for i in T if i==s[i]]))
 return dict(q=q,s=s,F=f,P=p,bad=bad,distinct_sums=len(set(h)))
if __name__=='__main__':
 for q in [3,5,7]:
  data=tables(q,Path(f's{q}.txt').read_text(encoding='utf8').splitlines()[-1])
  Path(f'cert{q}.json').write_text(json.dumps(data),encoding='utf8')

