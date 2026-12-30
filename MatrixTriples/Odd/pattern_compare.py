from pathlib import Path
import json
data=json.loads(Path(__file__).with_name('templates.json').read_bytes())
def bit(a):return int(a<0)
def word(ar):return sum(bit(a)<<i for i,a in enumerate(ar))
def pack(i,j,k,l,u,v,w):
    # X=(i,j), Z=(k,l), sum image first of pair (j, wpoint) except nil row
    return i+5*j+25*k+125*l+625*u+3125*bit(v[0])+6250*bit(v[1])+12500*bit(w)
cases={}
for (A,B,kind,a,b,g,f),rows in data['inside']:
    n=[0,4,20][kind]+word([A,B]+([a,b] if kind else [])+([f] if kind==2 else []))
    cases[n]=[pack(x[1],x[2],z[1],z[2],(0 if not s else s[1]+s[2]-x[2]),(x[3],z[3]),s[-1] if s else 0) for x,z,p,s in rows]
for sig,rows in data['stars']:
    cases[52+word(sig)]=[pack(i,4,4,j,k,(u,v),w) for i,j,k,u,v,w in rows]
def build(i,j):
    if j-i==1:return str(cases.get(i,[]))
    k=(i+j)//2
    return f'(if n < {k} then\n{build(i,k)}\nelse\n{build(k,j)})'
assert set(cases)==set(range(116))
t=Path(__file__).with_name('Lean').joinpath('Patterns.lean').read_text('utf-8')
assert build(0,117)==t.split('def table (n : ℕ) : List ℕ :=\n')[1].split('\ntheorem checked')[0]
num=0
for n in range(116):
    for r in cases[n]:
        if r%5==r//5%5 and r//25%5!=r//125%5:
            assert r//6250%2==r//12500%2
            num+=1
print("PASS 116 exact tables and",num,"type (ii) signs")
