"""Independent full ring verification. Standard library only. No import of the search code.
Use --all to check every direct certificate AND the inverse partner of each.
"""
from pathlib import Path
from itertools import product
import json,argparse,hashlib,zipfile,sys,re
root=Path(__file__).resolve().parent
def check(ok,msg):
    if not ok:raise AssertionError(msg)
def dump(t):return json.dumps(t,separators=(',',':')).encode('ascii')
def setup(order):
    global q,N,T,H,J,m,det,act,add,dot,left,right,vec,zero
    q=order;N=q**4;T=q*q
    check(q in (7,19,23),'order')
    H=sorted({a*a%q for a in range(1,q)})
    m=len(H);vec=list(product(range(q),repeat=2))
    def pair(i,j):return i%q*q+j%q
    # Precompute dot products, addition and the two columns of each right factor.
    dot=[[ (a*c+b*d)%q for c,d in vec] for a,b in vec]
    add=[[pair(a+c,b+d) for c,d in vec] for a,b in vec]
    left=[];right=[];det=[];J=[]
    for a,b,c,d in product(range(q),repeat=4):
        left.append(pair(a,c));right.append(pair(b,d))
        det.append((a*d-b*c)%q)
        r=a+d
        J.append(pair(r-a,-b)*T+pair(-c,r-d))
    act={}
    for a in H:
        s=[pair(a*i,a*j) for i,j in vec]
        act[a]=[t*T+u for t in s for u in s]
    zero=[0]*N
def quadratics():
    ans=[]
    for h,l in product(H,H):
        # Clear all denominators, test every square root directly.
        if not any((r*r*l*(h+l)+1+l)%q==0 for r in H):continue
        roots=[y for y in H if ((1+l*l)*(h+l)**2*y*y
              -4*h*l*(1+l)*(h+l)*y+h*(1+l)**2*(h*h+l*l))%q==0]
        if len(roots)==2:
            for a,b in [roots,roots[::-1]]:
                t=next(w for w in H if a*w%q==b)
                ans.append((h,t,l,a))
    return sorted(ans)
def arrows(data):
    check(len(data['core'])==8 and len(data['pairs'])*2+8==(N-1)//m,'length')
    s=[-1]*N;s[0]=0
    def setpair(x,z):
        check(0<x<N and 0<z<N,'range')
        for a in H:
            i=act[a][x];check(s[i]<0,'repeat input');s[i]=act[a][z]
    for x,z in data['core']:setpair(x,z)
    for x,z in data['pairs']:setpair(x,z);setpair(z,x)
    check(min(s)==0,'unfilled')
    return s
def reverse(c):
    inv=[-1]*N
    for j,i in enumerate(c):inv[i]=j
    check(min(inv)==0,'not a permutation')
    return inv
def lean(main,cols):
    sys.set_int_max_str_digits(20000)
    src=(root/'Lean'/'Data.lean').read_text('utf8')
    for name,data in zip(['tab','backF','backP','backS'],[cols[0]]+[reverse(c) for c in cols]):
        r=src.split('def '+name+' :',1)[1].split('def ',1)[0]
        lists=list(map(int,re.findall(r'^(\d+)',r,re.M)))
        check(len(lists)==20 and lists.pop()==0,name)
        for j,v in enumerate(lists):
            for k in range(1083):
                slot=j*1083+k
                x=slot+(109744 if slot>=13718 else 0)
                l=next((i for i in (*vec[x//T],*vec[x%T]) if i),0)
                check(v%131072==(data[x] if l in (0,1,18) else 0),('packed',name,slot))
                v>>=17
            check(v==0,'packed overflow')
    check(main['bad']==54,'main')
def verify(s,h,t,cross,export=None,main=False):
    F=[J[v] for v in s]
    P=[];S=[];B=[];G=[];W=[];C=[]
    for i,y in enumerate(F):
        r=dot[i//T];d=dot[i%T];a=left[y];b=right[y]
        p=(q*r[a]+r[b])*T+q*d[a]+d[b]
        v=add[i//T][y//T]*T+add[i%T][y%T]
        P.append(p);S.append(v)
        if s[s[i]]!=i:
            B.append(i)
            if det[i]:
                G.append(i)
                if s[s[s[s[i]]]]!=act[h][i]:raise AssertionError('h')
            elif s[s[i]]!=act[t][i]:raise AssertionError('t')
        if not det[i] and det[v]:W.append(i)
        if det[i] and not det[v]:C.append(i)
    cols=[F,P,S]
    for u in cols:
        rev=reverse(u)
        check([rev[z] for z in u]==list(range(N)),'left inverse')
    for a in H:
        o=act[a]
        check([F[v] for v in o]==[o[y] for y in F],('homogeneous',a))
        check([P[v] for v in o]==[act[a*a%q][y] for y in P],('product',a))
        check([S[v] for v in o]==[o[y] for y in S],('sum',a))
    check(len(G)==4*m and len(B)==6*m and len(W)==len(C)==cross,'target')
    check(F[0]==P[0]==S[0]==0,'zero')
    def orbit(x):return min(o[x] for o in act.values())
    for U,k in [(G,4),(list(set(B)-set(G)),2)]:
        a=U[0];orbs=set()
        for _ in range(k):orbs.add(orbit(a));a=s[a]
        check(len(orbs)==k and orbs==set(map(orbit,U)),'cycle')
    answer=dict(q=q,h=h,t=t,distinct=[N]*3,equations_per_column=m*N,unit=len(G),bad=len(B),
                crossing=len(W),opposite=len(C),F_sha256=hashlib.sha256(dump(F)).hexdigest())
    if main:lean(answer,cols)
    if export:
        export.mkdir(exist_ok=True,parents=True)
        (export/'witness.json').write_bytes(dump(F))
        with (export/'rows.csv').open('w',encoding='ascii',newline='') as f:
            f.write('input,F,product,sum,adjF,adjF2,detInput,detSum,bad\n')
            for i in range(N):
                f.write(f'{i},{F[i]},{P[i]},{S[i]},{s[i]},{s[s[i]]},{det[i]},{det[S[i]]},{int(s[s[i]]!=i)}\n')
    return answer
def one(d,flip=False,export=None,main=False):
    h,t=d['params'][:2]
    check(h in H and t in H[1:],'profile')
    s=arrows(d)
    if flip:h,t,s=pow(h,-1,q),pow(t,-1,q),reverse(s)
    good={(a,b) for a,b,l,y in quadratics()}
    count=(T-1)//2+(0 if (h,t) in good else q-1)
    return verify(s,h,t,count,export,main)
def family(archive,folder=None):
    with zipfile.ZipFile(archive) as zip:
        q0=json.loads(zip.read(zip.namelist()[0]))['q']
        setup(q0)
        names=sorted(zip.namelist());res=[];profiles=set();seen=set()
        check(len(names)=={7:3,19:40,23:55}[q],'parts')
        for name in names:
            d=json.loads(zip.read(name));check(d['q']==q,'order')
            for flip in [False,True]:
                f=folder/Path(name).stem if folder and not flip else None
                r=one(d,flip,f)
                r.update(source=name,inverse=flip)
                res.append(r);profiles.add((r['h'],r['t']))
                if r['crossing']==(T-1)//2:
                    h,t,l,u=d['params']
                    ll=pow(l,-1,q) if flip else l
                    seen.add((r['h'],r['t'],ll))
                    if not flip:
                        check((h,t,l,u) in quadratics(),'quadratic')
                        s=arrows(d)
                        x=d['core'][0][0]
                        def sm(x):
                            y=J[s[x]]
                            return add[x//T][y//T]*T+add[x%T][y%T]
                        check(act[l][J[sm(x)]]==sm(s[s[x]]),'lambda')
            print(q,name,'OK',flush=True)
        check(profiles==set(product(H,H[1:])),'profiles missing')
        check(seen=={x[:3] for x in quadratics()},'sharp types')
        return dict(q=q,profiles=len(profiles),quadratics=quadratics(),tables=res)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--all',action='store_true')
    p.add_argument('--family',type=int,choices=(7,19,23))
    p.add_argument('--export',type=Path)
    p.add_argument('--report',type=Path)
    a=p.parse_args()
    if not a.family:
        setup(19);d=json.loads((root/'seeds.json').read_bytes())
        r=one(d,export=a.export,main=True)
        print('PASS',r,flush=True)
        if a.report:
            a.report.mkdir(exist_ok=True,parents=True)
            (a.report/'main.json').write_bytes(dump(r))
    for order in ([7,19,23] if a.all else [a.family] if a.family else []):
        hist=family(root/f'family{order}.zip')
        print('PASS',order,hist['profiles'],len(hist['tables']))
        if a.report:
            a.report.mkdir(exist_ok=True,parents=True)
            (a.report/f'family{order}.json').write_text(json.dumps(hist,indent=1),encoding='utf8')
