"""Small independent numerical checks for the quotient-square argument, q=7.
No search tables are read. Provides corroboration, not the general proof.
"""
from itertools import product
from collections import Counter
import json
from recheck import H, R, zero, index, mul, add, adj, scale, rank, check, orbit

I = (1,0,0,1)
J = {x:orbit(adj(x)) for x in R}
O = {x:orbit(x) for x in R}
sing = {x:rank(x)==1 for x in R}
units = [t for t in R if rank(t)==2 and index[t]==O[t]]


def squares():
    stats = Counter()
    for a,d,v,h in product(H,range(1,7),H,H):
        # A^2 is a nonzero square. Diagonalize A and normalize B_01 to 1.
        g = ((a,0,0,7-a),(0,1,d,0),I,(0,7-v,v*d%7,0))
        for t in units:
            stats['normal_forms']+=1
            x = [mul(r,t) for r in g]
            z = x[1:]+[scale(h,x[0])]
            p = [mul(w,adj(y)) for w,y in zip(x,z)]
            check(len({O[u] for u in p})==4 and {J[u] for u in p}=={O[u] for u in p}, 'p')
            sums = [add(w,adj(y)) for w,y in zip(x,z)]
            labels = {O[u] for u in sums}
            if 0 in labels or len(labels)!=4:
                stats['sum_collision']+=1
                continue
            singles = [u for u in sums if J[u]==O[u]]
            outer = [u for u in sums if J[u] not in labels]
            if singles:
                stats['with_scalar']+=1
                check(len(singles)==1 and len(outer)==3, 'unexpected scalar and pairing')
                continue
            stats['unpaired_'+str(len(outer))]+=1
            check(len(outer)>=2,'closed square')
            if len(outer)!=2:
                continue
            # Try a two-orbit twist in rank one. From
            # X+JZ=JU and Z+t JX=b JV, recover X and Z up to a common factor.
            U,V = outer
            for b,t0 in product(H,(2,4)):
                c = pow(t0-1,-1,7)
                i = scale(c,add(scale(b,V),scale(-1,adj(U))))
                j = adj(scale(c,add(scale(t0,adj(U)),scale(-b,V))))
                if not sing[i] or not sing[j] or O[i]==O[j]:
                    continue
                first, second = mul(i,adj(j)),mul(j,adj(scale(t0,i)))
                if first==zero or O[first]==O[second]:
                    continue
                check(J[first]==O[second],'rank products')
                r = sums+[add(i,adj(j)),add(j,adj(scale(t0,i)))]
                check(len({O[u] for u in r})==6 and {O[u] for u in r}=={J[u] for u in r},'rank repair')
                stats['twist_records_'+str(h)]+=1
    return stats


def main():
    # Ranks over K of the five cyclic differences with a collinear insertion.
    def dim(rows):
        rows = [list(row) for row in rows]
        r = 0
        for col in range(4):
            u = next((i for i in range(r,len(rows)) if rows[i][col]),None)
            if u is None:
                continue
            rows[u],rows[r] = rows[r],rows[u]
            a = pow(rows[r][col],-1,7)
            rows[r] = [x*a%7 for x in rows[r]]
            for i in range(r+1,len(rows)):
                rows[i] = [(x-rows[i][col]*v)%7 for x,v in zip(rows[i],rows[r])]
            r+=1
        return r

    count = 0
    for a,h in product((3,5,6),H):
        rows = [(1,6,0,0),(0,1,6,0),(0,0,1,6),((-a)%7,0,0,1),((a-h)%7,0,0,0)]
        check(dim(rows)==4,'insertion')
        count+=1
    print(json.dumps(dict(insertion_ranks_checked=count,square_cases=squares()),indent=1,sort_keys=True))


if __name__=='__main__':
    main()
