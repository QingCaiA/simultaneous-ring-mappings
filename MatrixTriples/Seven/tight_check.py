"""Read the second certificate with ordinary matrices. Independent of both searches."""
import csv
import json
import sys
from collections import Counter
from hashlib import sha256
from recheck import R,root,H,zero,rank,add,mul,adj,orbit,index,check,get,scale,col_size,unpack


def main():
    seeds = get('tight-seeds.json')
    check(len(seeds['pairs'])==396, 'pair count')
    s = {zero:zero}
    arrows = seeds['core']
    check(arrows==[[1845,2365],[2365,1273],[1273,1599],[1599,1233],
                   [13,24],[24,19],[345,345],[346,346]], 'arrows')
    for r,t in arrows + seeds['pairs'] + [[v,u] for u,v in seeds['pairs']]:
        check(0<r<2401 and 0<t<2401,'index bound')
        for h in H:
            x = scale(h,R[r])
            check(x not in s,'overlap')
            s[x] = scale(h,R[t])
    check(set(s)==set(s.values())==set(R),'partner permutation')
    f = {x:adj(s[x]) for x in R}
    p = {x:mul(x,f[x]) for x in R}
    w = {x:add(x,f[x]) for x in R}
    check([index[f[x]] for x in R]==get('tight-witness.json')==unpack('tab','Tight'), 'value bank')
    check(all(rank(x)==rank(f[x])==rank(p[x]) for x in R),'rank')
    reps = [x for i,x in enumerate(R) if i and i==orbit(x)]
    lengths = {}
    for col, name, bank in ((f,'F','backF'),(p,'XF','backP'),(w,'X+F','backS')):
        lengths[name] = col_size(col.values())
        check({orbit(col[x]) for x in reps}=={index[x] for x in reps}, name+' orbits')
        back = unpack(bank,'Tight')
        check(all(back[index[col[x]]]==index[x] for x in R),bank)
    for h in H:
        for x in R:
            y = scale(h,x)
            check(f[y]==scale(h,f[x]) and p[y]==scale(h*h,p[x]) and w[y]==scale(h,w[x]),
                  ('homogeneity',h,x))
    seen = set()
    cycles = Counter()
    long = []
    for x in R:
        if x in seen:
            continue
        y,part = x,[]
        while y not in seen:
            seen.add(y)
            part.append(index[y])
            y = s[y]
        check(y==x and all(rank(R[z])==rank(x) for z in part),'orbit')
        if len(part)>2:
            long.append(part)
        cycles[(rank(x),len(part))]+=1
    check(cycles=={(0,1):1,(1,2):189,(1,6):1,(2,1):6,(2,2):999,(2,12):1},'cycle census')
    bad = {r:[index[x] for x in R if rank(x)==r and s[s[x]]!=x] for r in (1,2)}
    check(len(bad[1])==6 and len(bad[2])==12,'exceptions')
    fixed = [x for x in R if x!=zero and s[x]==x]
    check(sorted((x[0]*x[3]-x[1]*x[2])%7 for x in fixed)==list(range(1,7)),'det')
    check(sorted((x[0]+x[3])%7 for x in fixed)==list(range(1,7)),'trace')
    with (root/'tight-rows.csv').open(encoding='utf8',newline='') as fh:
        it = csv.reader(fh)
        check(len(next(it))==25,'columns')
        rows = list(it)
        check(len(rows)==2401,'rows')
        for i,x in enumerate(R):
            a = [i,*x,index[f[x]],*f[x],index[p[x]],*p[x],index[w[x]],*w[x],
                 index[s[x]],index[s[s[x]]],rank(x),rank(w[x]),int(i in bad[2])]
            check(a==list(map(int,rows[i])),i)
    headers = ['X','Y','orbY','orbXY','orbSum','rankX','rankSum']
    data = [[index[x],index[f[x]],orbit(f[x]),orbit(p[x]),orbit(w[x]),rank(x),rank(w[x])]
            for x in reps]
    if '--orbits' in sys.argv:
        with (root/'tight-orbits.csv').open('x',encoding='utf8',newline='') as fh:
            writer = csv.writer(fh)
            writer.writerow(headers)
            writer.writerows(data)
    with (root/'tight-orbits.csv').open(encoding='utf8',newline='') as fh:
        it = csv.reader(fh)
        check(next(it)==headers and list(it)==[list(map(str,k)) for k in data],'compressed')
    audit = dict(result='PASS', H=H, inputs=len(f), distinct=lengths, orbits=len(reps),
                 byRank=Counter(map(rank,reps)), equivarianceRows=len(H)*len(R),
                 longCycles=long, cyclesByRankAndLength={str(k):v for k,v in cycles.items()},
                 badByRank=bad, fixedNonzero=list(map(index.get,fixed)),
                 rankTransitions=Counter(str(rank(x))+'->'+str(rank(w[x])) for x in R),
                 reverseOrderDistinct=len({mul(f[x],x) for x in R}),
                 scalarOptions=Counter(len({orbit(add(x,scale(h,f[x]))) for h in H}) for x in reps),
                 coreSumsAndProducts=[[r,t,index[w[R[r]]],index[p[R[r]]]] for r,t in arrows],
                 tableSHA256=sha256((root/'tight-witness.json').read_bytes()).hexdigest())
    print(json.dumps(audit,indent=2,sort_keys=True))


if __name__=='__main__':
    main()
