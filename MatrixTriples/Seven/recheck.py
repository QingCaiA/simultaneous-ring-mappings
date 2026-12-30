"""Independent checker. Python 3.11+, standard library. No imports from the construction."""
from pathlib import Path
from itertools import product
from collections import Counter
from hashlib import sha256
import csv
import json
import re
import sys

root = Path(__file__).resolve().parent
q = 7
H = (1, 2, 4)
R = list(product(range(q), repeat=4))
index = {x:i for i, x in enumerate(R)}
zero = R[0]


def check(test, label):
    if not test:
        raise ValueError(label)


def get(name):
    return json.loads((root/name).read_bytes())


def mul(x,y):
    return tuple(sum(x[2*i+k]*y[2*k+j] for k in range(2)) % q
                 for i in range(2) for j in range(2))


def add(x,y):
    return tuple((i+j)%q for i,j in zip(x,y))


def scale(h,x):
    return tuple(h*t%q for t in x)


def conj(h,x):
    return mul(mul((h,0,0,1),x),(pow(h,-1,q),0,0,1))


def rank(x):
    a,b,c,d = x
    return int(x!=zero) + int(a*d%q!=b*c%q)


def adj(x):
    return tuple(((x[0]+x[3] if i in (0,3) else 0)-u)%q for i,u in enumerate(x))


def orbit(x):
    return min(index[scale(h,x)] for h in H)


def group(x, paired):
    choices = [x,adj(x)] if paired else [x]
    return frozenset(orbit(conj(h,y)) for h in H for y in choices)


def col_size(a):
    check(set(a)==set(R) and len(a)==len(R), 'not a permutation')
    return len(set(a))


def unpack(name,module='Seven'):
    t = (root/'Lean'/(module+'.lean')).read_text('utf8')
    hit = re.findall(r'(?m)^noncomputable def '+name+r' : ℕ := (0x[0-9a-f]+)$', t)
    check(len(hit)==1, name)
    n = int(hit[0],16)
    check(n.bit_length()<=12*len(R), 'bank length')
    return [(n >> (12*i))&4095 for i in range(len(R))]


def main():
    seed = get('seeds.json')
    check({k:len(v) for k,v in seed.items()} == {
        'gl_cycle':4,'rank_one_cycle':4,'fixed':2,'unit_pairs':6,
        'rank_one_pairs':26,'conjugate_pairs':121}, 'seed schema')
    check(seed['gl_cycle']==[56,91,344,349] and seed['rank_one_cycle']==[43,2065,637,295], 'model cycles')
    s = {zero:zero}
    part = {zero:'zero'}

    def install(ids, name, turn=1):
        loop = [conj(turn,R[i]) for i in ids]
        check(all(0<i<len(R) for i in ids), 'seed range')
        for x,y in zip(loop,loop[1:]+loop[:1]):
            for a in H:
                u = scale(a,x)
                check(u not in s, ('reused input', u))
                s[u] = scale(a,y)
                part[u] = name

    for name in ('gl_cycle','rank_one_cycle'):
        install(seed[name],name)
    for i in seed['fixed']:
        install([i],'fixed')
    for name in ('rank_one_pairs','unit_pairs','conjugate_pairs'):
        for pair in seed[name]:
            for h in (H if name=='conjugate_pairs' else [1]):
                install(pair,name,h)
    check(set(s)==set(R) and set(s.values())==set(R),'s')
    for name, r in (('gl_cycle',2),('rank_one_cycle',1),('unit_pairs',2),('rank_one_pairs',1),('fixed',2)):
        check(all(rank(x)==r for x in R if part[x]==name),name)

    witness = get('witness.json')
    check(witness==unpack('tab')==[index[adj(s[x])] for x in R], 'witness / seeds / Lean')
    F = dict(zip(R,map(R.__getitem__,witness)))
    P = {x:mul(x,F[x]) for x in R}
    S = {x:add(x,F[x]) for x in R}
    names = ['F','XF','X+F']
    lengths = []
    for name,col,bank in zip(names,[F,P,S],['backF','backP','backS']):
        lengths.append(col_size(col.values()))
        back = unpack(bank)
        check(all(back[index[col[x]]]==i for i,x in enumerate(R)), 'left inverse '+name)
    check(all(rank(x)==rank(F[x])==rank(P[x]) for x in R), 'rank preservation')
    check(all(s[x]==adj(F[x]) for x in R), 'adjugate')
    failures = {r:[index[x] for x in R if rank(x)==r and s[s[x]]!=x] for r in (1,2)}
    for r,name in ((1,'rank_one_cycle'),(2,'gl_cycle')):
        check(len(failures[r])==12 and failures[r]==[index[x] for x in R if part[x]==name], 'bad')
    fixed = [x for x in R if x!=zero and s[x]==x]
    check(sorted((x[0]*x[3]-x[1]*x[2])%7 for x in fixed)==list(range(1,q)),'fixed det')
    check(sorted((x[0]+x[3])%7 for x in fixed)==list(range(1,q)),'fixed trace')
    check(all(s[s[s[s[x]]]]==x for x in R),'order')
    for h,x in product(H,R):
        z = scale(h,x)
        check(F[z]==scale(h,F[x]) and S[z]==scale(h,S[x]) and
              P[z]==scale(h*h,P[x]) and s[z]==scale(h,s[x]), (h,x))
    reps = [x for i,x in enumerate(R) if i and i==orbit(x)]
    check(len(reps)==800 and Counter(map(rank,reps))=={1:128,2:672},'input orbits')
    for col in (F,P,S):
        check(sorted(orbit(col[x]) for x in reps)==list(map(index.get,reps)), 'orbit coverage')
    headers = ['X','Y','orbY','orbXY','orbSum','rankX','rankSum','piece']
    table = [[index[x],index[F[x]],orbit(F[x]),orbit(P[x]),orbit(S[x]),rank(x),rank(S[x]),part[x]]
             for x in reps]
    if '--orbits' in sys.argv:
        with (root/'orbits.csv').open('x',newline='',encoding='utf8') as f:
            w = csv.writer(f)
            w.writerow(headers)
            w.writerows(table)
    with (root/'orbits.csv').open(encoding='utf8',newline='') as f:
        it = csv.reader(f)
        check(next(it)==headers and list(it)==[list(map(str,r)) for r in table], 'compressed table')
    with (root/'rows.csv').open(encoding='utf8',newline='') as f:
        it = csv.reader(f)
        check(len(next(it))==25,'header')
        rows = list(it)
        check(len(rows)==len(R),'row count')
        for i,x in enumerate(R):
            actual = [int(k) for k in rows[i]]
            want = [i,*x,index[F[x]],*F[x],index[P[x]],*P[x],index[S[x]],*S[x],
                    index[s[x]],index[s[s[x]]],rank(x),rank(S[x]),int(i in failures[2])]
            check(actual==want, ('csv',i))
    tail = [x for x in reps if part[x]=='conjugate_pairs']
    check(all(F[conj(h,x)]==conj(h,F[x]) for h in H for x in R
              if part[x]=='conjugate_pairs'),'restricted conjugation')
    counts = []
    for paired,col in ((False,{x:x for x in R}),(True,P),(True,S)):
        g = {group(col[x],paired) for x in tail}
        check(len(g)==(121 if paired else 242),'free parts')
        check(all(len(v)==(6 if paired else 3) for v in g),'orbit sizes')
        check(set.union(*(set(v) for v in g))=={orbit(col[x]) for x in tail}, 'closure')
        counts.append([len(g),sum(rank(R[min(v)])==1 for v in g)])
    tr = Counter(str(rank(x))+'->'+str(rank(S[x])) for x in R)
    check(tr=={'0->0':1,'1->1':108,'1->2':276,'2->1':276,'2->2':1740},'sum ranks')
    multi = Counter(len({orbit(add(x,scale(h,F[x]))) for h in H}) for x in reps)
    check(multi=={3:800}, 'scalar flexibility')
    audit = dict(result='PASS',q=q,H=H,inputs=len(R),distinct=dict(zip(names,lengths)),
                 orbits=dict(total=len(reps),byRank=Counter(map(rank,reps))),
                 equivarianceRows=len(R)*len(H),badByRank=failures,
                 fixedNonzero=list(map(index.get,fixed)),rankTransitions=tr,
                 pieces=Counter(part.values()),tailTotalAndRankOne=counts,
                 diagonalConjugationFailures=sum(F[conj(2,x)]!=conj(2,F[x]) for x in R),
                 scalarOptions=multi,
                 reverseOrderDistinct=len({mul(F[x],x) for x in R}),
                 tableSHA256=sha256((root/'witness.json').read_bytes()).hexdigest())
    print(json.dumps(audit,indent=2,sort_keys=True))


if __name__=='__main__':
    main()
