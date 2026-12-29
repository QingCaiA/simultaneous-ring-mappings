from pathlib import Path
import json,collections
d=Path(__file__).resolve().parent
def rows(x):
 a,b=divmod(x,25)
 return [divmod(a,5),divmod(b,5)]
def enc(m):
 n=0
 for r in m:
  for c in r:n=n*5+c%5
 return n
def J(x):
 (a,b),(c,e)=rows(x);return enc([(e,-b),(-c,a)])
def plus(x,y):return enc([[a+b for a,b in zip(u,v)] for u,v in zip(rows(x),rows(y))])
def mul(x,y):return enc([[sum(a*b for a,b in zip(r,c)) for c in zip(*rows(y))] for r in rows(x)])
def verify():
 t=json.loads((d/'witness.json').read_bytes());f=t['F'];R=list(range(625))
 s=[J(y) for y in f];p=[mul(i,f[i]) for i in R];u=[plus(i,f[i]) for i in R]
 assert sorted(p)==sorted(f)==R and all(s[s[i]]==i for i in R)
 assert p==t['P'] and s==t['s'] and u==t['S']
 assert t['missing']==sorted(set(R)-set(u)) and len(set(u))==597 and len(t['missing'])==28
 assert collections.Counter(collections.Counter(u).values())=={1:569,2:28}
 lean=(d/'Lean/SumFive.lean').read_text(encoding='utf8')
 vals=dict(vals=f,invP=[p.index(i) for i in R],invF=[f.index(i) for i in R],reps=[u.index(i) for i in sorted(set(u))],names=[sorted(set(u)).index(i) if i in u else 0 for i in R])
 for a,c in vals.items():
  n=int(lean.split('def '+a+' : ℕ := ')[1].splitlines()[0],16)
  for v in c:assert n%1024==v;n//=1024
  assert n==0
 print('OK. F 625, P 625, S 597. All 625 rows and five Lean constants agree. 28 double fibres.')
if __name__=='__main__':
 assert __debug__
 verify()
