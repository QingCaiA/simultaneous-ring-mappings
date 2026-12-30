"""Independent check of the 625 rows, old owners, orbit resources, and Lean constants.
The default is read-only. Python 3.11+ standard library. No C, Lean or search code imported.
"""
import argparse
import csv
import hashlib
import io
import itertools
import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent
IDS = range(625)
BASE = '1401fda2041797fb0e7d90be1cb56548e32386503691808883bb6a50c81af5b7'
H = [269, 279, 404, 512, 564, 594, 602, 603]
D = {26:[86,408],52:[30,412],186:[308,451],216:[43,399],
     225:[60,382],325:[112,355],379:[157,252],503:[251,282]}


def check(test, msg):
    if not test:
        raise ValueError(msg)


def load(name):
    return json.loads((ROOT/name).read_bytes())


def digest(name):
    return hashlib.sha256((ROOT/name).read_bytes()).hexdigest()


# Two actual rows. The product uses a generic row-column dot product.
def matrix(n):
    return tuple(tuple(n//(5**(3-2*i-j)) % 5 for j in (0,1)) for i in (0,1))


A = list(map(matrix, IDS))


def encode(M):
    n = 0
    for row in M:
        for v in row:
            n = 5*n + v % 5
    return n


def product(x,y):
    return encode([[sum(a*b for a,b in zip(u,v)) for v in zip(*A[y])] for u in A[x]])


def add(x,y):
    return encode([[a+b for a,b in zip(u,v)] for u,v in zip(A[x],A[y])])


def sub(x,y):
    return encode([[a-b for a,b in zip(u,v)] for u,v in zip(A[x],A[y])])


def adj(x):
    ((a,b),(c,d)) = A[x]
    return encode(((d,-b),(-c,a)))


def turn(x,t):
    u = encode(((1,t),(0,1)))
    v = encode(((1,-t),(0,1)))
    return product(product(u,x),v)


def det(x):
    ((a,b),(c,d)) = A[x]
    return (a*d-b*c) % 5


def trace(x):
    return (A[x][0][0]+A[x][1][1]) % 5


def rank(x):
    return 2 if det(x) else int(bool(x))


def inverse(L):
    check(sorted(L)==list(IDS), 'inverse of a nonpermutation')
    return [L.index(i) for i in IDS]


def independently(F):
    check(len(F)==625 and all(type(y)==int and y in IDS for y in F), 'invalid values')
    inverse(F)
    P = [product(x,y) for x,y in enumerate(F)]
    S = [add(x,y) for x,y in enumerate(F)]
    s = [adj(y) for y in F]
    inverse(P)
    check(all(s[s[x]]==x and rank(x)==rank(F[x])==rank(P[x]) for x in IDS), 'layer or involution')
    return dict(q=5,s=s,F=F,P=P,S=S,missing=sorted(set(IDS)-set(S)))


def unpack(name,key,L):
    src = (ROOT/'Lean'/(name+'.lean')).read_text('utf8')
    nums = re.findall(r'^noncomputable def '+key+r' : ℕ := (0x[0-9a-f]+)$',src,re.M)
    check(len(nums)==1, (name,key))
    n = int(nums[0],16)
    check([n >> (10*i) & 1023 for i in range(len(L))]==L and n >> (10*len(L))==0,(name,key))


def baseline():
    check(digest('baseline.json')==BASE, 'wrong baseline')
    b = load('baseline.json')
    check(b==independently(b['F']), 'baseline mismatch')
    S,F,P = b['S'],b['F'],b['P']
    doubles = {k:[i for i in IDS if S[i]==k] for k,m in Counter(S).items() if m>1}
    check(doubles==D and b['missing']==H, 'conflicts')
    vals = sorted(set(S))
    for k,l in dict(vals=F,invF=inverse(F),invP=inverse(P),reps=[S.index(i) for i in vals],
                    names=[vals.index(i) if i in vals else 0 for i in IDS]).items():
        unpack('Improved',k,l)
    ownersF, ownersP = inverse(F),inverse(P)
    inside = set(itertools.chain.from_iterable(D.values()))
    frozen = set(IDS)-inside
    local = []
    for x,u in itertools.product(sorted(inside),repeat=2):
        y = F[u]
        p = product(x,y)
        if ownersP[p] in inside:
            local.append([x,y,p,add(x,y)])
    free = [r for r in local if r[3] not in {S[x] for x in frozen}]
    direct = [r for r in free if r[3] in H]
    check(len(local)==38 and sorted(r[3] for r in direct)==[404,603], 'local rows')
    peel = [86,157,251,408,60,252,282,382,112,412,30,308,355,451,43,399]
    sides = [0]*4+[1]*4+[2]*2+[0]*4+[1]*2
    unpack('Frozen','orderTable',peel)
    unpack('Frozen','sides',sides)
    unpack('Frozen','indexTable',[peel.index(x) if x in peel else 0 for x in IDS])
    unpack('Frozen','outsideIndex',[S.index(x) if S.count(x)==1 else 625 for x in IDS])
    unpack('Frozen','mates',[next(y for y in peel if y!=x and S[x]==S[y]) for x in peel])
    triples = [(x,ownersF[y],ownersP[p]) for x,y,p,s in local]
    rounds = []
    active = inside.copy()
    for lo,hi in ((0,10),(10,16)):
        current = [t for t in triples if set(t)<=active]
        for x,j in zip(peel[lo:hi],sides[lo:hi]):
            check([t for t in current if t[j]==x]==[(x,x,x)], ('forced',j,x))
        rounds.append(dict(active=sorted(active),candidates=len(current),
                           forced=list(zip(peel[lo:hi],sides[lo:hi]))))
        active.difference_update(peel[lo:hi])
    check(not active, 'incomplete forcing')
    fees = {}
    for h in H:
        demand = Counter()
        for x in IDS:
            y = sub(h,x)
            p = product(x,y)
            if rank(x)==rank(y)==rank(p):
                demand[len({x,ownersF[y],ownersP[p]} & frozen)] += 1
        fees[h] = [demand[j] for j in range(4)]
    report = dict(count=[len(set(b[k])) for k in 'FPS'],multiplicities=dict(Counter(Counter(S).values())),
                  doubles=doubles,missing=H,localRows=local,avoidFrozenS=free,localHolesReached=direct,
                  eligibleByDistinctOutsideOwners0to3=fees,rounds=rounds)
    return b,inside,ownersF,ownersP,report


def expand():
    seeds = load('construction/seeds.json')
    names = ['fixed','singular','upper','orbits']
    check([len(seeds[k]) for k in names]==[5,22,28,52], 'seed sizes')
    L = [r for k in names for r in seeds[k]]
    unpack('Blocks','starts',[r[0] for r in L])
    unpack('Blocks','ends',[r[1] for r in L])
    order, F, label = [], [None]*625, [None]*625
    for i,(x,y) in enumerate(L):
        check((x==y)==(i<5), 'fixed point')
        for t in range(5 if i>=55 else 1):
            u,v = turn(x,t),turn(y,t)
            for a,b in ([(u,v),(v,u)] if u!=v else [(u,v)]):
                check(F[a] is None, ('duplicate input',a))
                order.append(a)
                F[a] = adj(b)
                label[a] = (i,t)
    unpack('Blocks','address',inverse(order))
    w = independently(F)
    inverse(w['S'])
    check(w==load('witness625.json'), 'seed expansion and witness differ')
    for k,l in dict(dataF=F,backF=inverse(F),backP=inverse(w['P']),backS=inverse(w['S'])).items():
        unpack('Complete',k,l)
    return w,order,label


def cover(w,order):
    import math
    core = set(order[:105])
    rot = [{turn(x,j) for j in range(5)} for x in IDS]
    orb = [rot[x]|rot[adj(x)] for x in IDS]
    parts = {}
    for k,column in (('X',list(IDS)),('F',w['F']),('P',w['P']),('S',w['S'])):
        out = set(IDS)-{column[i] for i in core}
        orbs = rot if k in ('X','F') else orb
        check(len(out)==520 and all(orbs[x]<=out and len(orbs[x])==(5 if k in ('X','F') else 10)
                                    for x in out), ('partition',k))
        reps = sorted(x for x in out if x==min(orbs[x]))
        parts[k] = dict(groups=len(reps),trace=sum(map(trace,reps))%5,
                        unitDetProduct=math.prod(det(x) for x in reps if det(x))%5,
                        rankOne=sum(rank(x)==1 for x in reps),reps=reps)
    check(parts['X']['trace']==parts['S']['trace']==2, 'trace balance')
    check(parts['X']['unitDetProduct']==parts['P']['unitDetProduct']==4, 'determinant balance')
    candidates = set()
    RP,RS = set(parts['P']['reps']),set(parts['S']['reps'])
    for x in parts['X']['reps']:
        for z in parts['X']['reps']:
            if z<=x or rank(x)!=rank(z):
                continue
            for y in rot[z]:
                p,s = min(orb[product(x,adj(y))]),min(orb[add(x,adj(y))])
                if p in RP and s in RS:
                    candidates.add((x,y,p,s))
    check(len(candidates)==13092, 'candidate count')
    selected = []
    for x,y in load('construction/seeds.json')['orbits']:
        p,s = min(orb[product(x,adj(y))]),min(orb[add(x,adj(y))])
        check((x,y,p,s) in candidates, 'candidate not present')
        selected.append([x,min(rot[y]),p,s,y])
    check(sorted(t for r in selected for t in r[:2])==parts['X']['reps']
          and sorted(r[2] for r in selected)==sorted(RP)
          and sorted(r[3] for r in selected)==sorted(RS), 'orbit coverage')
    return dict(resources=parts,candidates=len(candidates),selected_X1_X2_P_S_partner=selected)


def evaluate():
    b,inside,U,V,old = baseline()
    w,order,label = expand()
    csvfile = io.StringIO(newline='')
    writer = csv.writer(csvfile,lineterminator='\n')
    writer.writerow('X,F,P,S,s,oldF,oldP,oldS,changed,oldConflict,oldOwnerF,oldOwnerP,seed,t'.split(','))
    real = []
    for x in IDS:
        y,p,s = [w[k][x] for k in 'FPS']
        row = [x,y,p,s,w['s'][x],b['F'][x],b['P'][x],b['S'][x],int(y!=b['F'][x]),
               int(x in inside),U[y],V[p],*label[x]]
        writer.writerow(row)
        if s in H:
            real.append([s,x,y,p,U[y],V[p]])
    agree = {k:[x for x in IDS if w[k][x]==b[k][x]] for k in 'FPS'}
    check(agree['F']==[0,78,208] and agree['F']==agree['S'], 'change count')
    shear = [x for x in IDS if turn(w['F'][x],1)!=w['F'][turn(x,1)]]
    check(len(shear)==64 and set(shear)<=set(order[:105]), 'commutation')
    now = dict(count=[len(set(w[k])) for k in 'FPS'],eachOnce=all(Counter(w[k])==Counter(IDS) for k in 'FPS'),
               fixedPoints=[x for x in IDS if w['s'][x]==x],breaks=shear,
               unchanged=agree,modifiedConflict=len(inside-set(agree['F'])),
               modifiedOutside=len(set(IDS)-inside-set(agree['F'])),repairs_S_X_F_P_U_V=sorted(real))
    files = {'baseline':'baseline.json','witness':'witness625.json','seeds':'construction/seeds.json'}
    hashes = {k:digest(f) for k,f in files.items()}
    lock = load('lock.json')
    check(all(lock[k]==h for k,h in hashes.items()), 'lock')
    return dict(sha256=hashes,baseline=old,solution=now,orbitCover=cover(w,order)),csvfile.getvalue()


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--search',action='store_true',help='also run the constructive search')
    p.add_argument('--export',type=Path,help='write reports to a new directory')
    args = p.parse_args()
    info,table = evaluate()
    if args.export:
        args.export.mkdir(exist_ok=False,parents=True)
        (args.export/'rows.csv').write_text(table,encoding='utf8',newline='\n')
        (args.export/'independent.json').write_text(json.dumps(info,indent=1)+'\n',encoding='utf8',newline='\n')
    else:
        check((ROOT/'rows.csv').read_bytes()==table.encode(), 'csv comparison')
        check(load('evidence/independent.json')==json.loads(json.dumps(info)), 'evidence comparison')
    if args.search:
        p = subprocess.run([sys.executable,'-B','-X','utf8',str(ROOT/'construction/search.py')],
                           stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True,timeout=120)
        check(json.loads(p.stdout)==load('construction/seeds.json'), 'search result')
        print(p.stderr.decode().strip().replace('\r\n','\n'))
        print('PASS 107 seeds from the search')
    print('PASS original 617, joint 625/625/625, involution, 622 changed rows, all packed data')


if __name__=='__main__':
    main()
