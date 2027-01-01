"""Independent verification for odd prime fields. No third-party dependencies."""
import sys,json
from pathlib import Path
def check(data):
    q=data['q']
    if not (q>=5 and q%4==1 and all(q%i for i in range(2,q))):
        raise ValueError('not a prime of the required class')
    H=data['H']
    if not (len(set(H))==len(H) and len(H)%2==1 and 1 in H and all(0<h<q and all(h*k%q in H for k in H) for h in H)):
        raise ValueError('wrong H')
    if sorted(H)!=sorted({pow(i,4,q) for i in range(1,q)}):
        raise ValueError('not fourth powers')
    if len(data['fixed'])!=4:raise ValueError('expected four fixed orbits')
    def decode(n):
        if not 0<n<q**4:raise ValueError('invalid digit sequence')
        digits=[]
        for _ in range(4):
            n,d=divmod(n,q)
            digits.append(d)
        return tuple(reversed(digits))
    def scale(k,x):
        return tuple((k*a)%q for a in x)
    def J(x):
        a,b,c,d=x
        return d,(-b)%q,(-c)%q,a
    def rank(x):
        a,b,c,d=x
        return 2 if (a*d-b*c)%q else int(any(x))
    def mul(x,y):
        return tuple(sum(x[2*i+l]*y[2*l+j] for l in range(2))%q for i in range(2) for j in range(2))
    zero=(0,0,0,0)
    f={zero:zero}
    def extend(x,y):
        for h in H:
            u=scale(h,decode(x))
            if u in f:raise ValueError('duplicate input')
            f[u]=J(scale(h,decode(y)))
    for x in data['fixed']:extend(x,x)
    for x,y in data['pairs']:
        extend(x,y)
        extend(y,x)
    N=q**4
    if len(f)!=N:raise ValueError('incomplete function')
    if any(f[scale(h,x)]!=scale(h,y) for h in H for x,y in f.items()):raise ValueError('homogeneity')
    if any(J(f[J(y)])!=x for x,y in f.items()):raise ValueError('s^2')
    sizes=[len(set(f.values())),len({mul(x,y) for x,y in f.items()}),len({tuple((a+b)%q for a,b in zip(x,y)) for x,y in f.items()})]
    if sizes!=[N]*3:raise ValueError(f'bad columns {sizes}')
    cross=sum(rank(x)==1 and rank(tuple((a+b)%q for a,b in zip(x,y)))==2 for x,y in f.items())
    if 2*cross!=q*q-1:raise ValueError('crossing not sharp')
    return dict(q=q,H=H,inputs=N,fixed_nonzero_orbits=len(data['fixed']),ordinary_pairs=len(data['pairs']),distinct_F_product_sum=sizes,homogeneous=True,s_squared_identity=True,rank1_to_unit_sum=cross,meets_bound=(2*cross==q*q-1))
if __name__=='__main__':
    files=list(map(Path,sys.argv[1:])) or sorted(Path(__file__).resolve().parent.glob('found*.json'))
    if not files:raise ValueError('no witness found')
    for name in files:print(json.dumps(check(json.loads(name.read_text(encoding='utf8')))))

