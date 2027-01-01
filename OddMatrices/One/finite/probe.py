"""Second verifier and a deliberate single relative-scalar change. Standard library only."""
from pathlib import Path
from array import array
from hashlib import sha256
import json, sys

def require(cond,why):
    if not cond:
        raise ValueError(why)

def probe(q):
    data=json.loads((Path(__file__).parent/f'found{q}.json').read_text(encoding='utf8'))
    H=sorted(set(pow(x,4,q) for x in range(1,q)))
    require(data['q']==q and data['H']==H,'field or scalars')
    n=q**4
    def pack(a,b,c,d):
        return ((a%q*q+b%q)*q+c%q)*q+d%q
    def unpack(x):
        return x//(q*q*q),x//(q*q)%q,x//q%q,x%q
    def adj(x):
        a,b,c,d=unpack(x)
        return pack(d,-b,-c,a)
    def times(h,x):
        a,b,c,d=unpack(x)
        return pack(h*a,h*b,h*c,h*d)
    def unit(x):
        a,b,c,d=unpack(x)
        return (a*d-b*c)%q!=0
    def ps(x,y):
        a,b,c,d=unpack(x)
        f,g,h,i=unpack(y)
        return pack(a*f+b*h,a*g+b*i,c*f+d*h,c*g+d*i),pack(a+f,b+g,c+h,d+i)
    s=array('i',[-1])*n
    s[0]=0
    for x in data['fixed']:
        for r in H:
            a=times(r,x)
            require(s[a]==-1,'fixed overlap')
            s[a]=a
    def put(x,z,replace=False):
        for r in H:
            a,b=times(r,x),times(r,z)
            require(a!=b and (replace or s[a]==s[b]==-1),'input reuse')
            s[a]=b
            s[b]=a
    for x,z in data['pairs']:
        put(x,z)
    def measure():
        seen=[bytearray(n) for _ in range(3)]
        first=array('i',[-1])*n
        duplicate=None
        cross=back=0
        fixed=0
        for x,t in enumerate(s):
            require(t>=0 and s[t]==x,'involution')
            y=adj(t)
            p,w=ps(x,y)
            seen[0][y]=seen[1][p]=seen[2][w]=1
            require((not x)==(not p)==(not y) and unit(x)==unit(y)==unit(p),'rank')
            if x==t:
                fixed+=1
            if unit(x)!=unit(w):
                if unit(w):
                    cross+=1
                else:
                    back+=1
            if first[w]!=-1 and duplicate is None:
                duplicate=[first[w],x,w]
            first[w]=x
        require(fixed==q,'fixed count')
        return dict(sizes=list(map(sum,seen)),cross=cross,back=back,fixed=fixed,collision=duplicate)
    original=measure()
    require(original['sizes']==[n,n,n] and original['cross']==original['back']==(q*q-1)//2,'full result')
    f=array('I',map(adj,s))
    require(f.itemsize==4,'need 32-bit array words')
    if sys.byteorder!='little':
        f.byteswap()
    digest=sha256(f.tobytes()).hexdigest()
    # Keep the same orbits and products, but replace the representative z by h*z.
    for j,(x,z) in enumerate(data['pairs']):
        if not unit(x):
            continue
        h=H[1]
        zz=times(h,z)
        w=ps(x,adj(z))[1]
        u=ps(x,adj(zz))[1]
        if not unit(w) or not unit(u) or u in {times(a,y) for a in H for y in (w,adj(w))}:
            continue
        put(x,zz,True)
        broken=measure()
        require(broken['sizes']==[n,n,n-2*len(H)] and broken['cross']==original['cross'],'wrong mutation')
        inputs=broken['collision'][:2]
        broken['rows']=[[a,adj(s[a]),*ps(a,adj(s[a]))] for a in inputs]
        return dict(q=q,F_u32LE_sha256=digest,original=original,change=dict(pair_index=j,x=x,z=z,h=h,hz=zz),modified=broken)
    raise ValueError('missing test mutation')

if __name__=='__main__':
    for prime in (13,29):
        print(json.dumps(probe(prime)))
