"""Independent finite verification. No dependency on discovery code, solvers or Lean.
In read-only mode, expand every witness and compare the main CSVs and Lean tables.
Use --export DIR to also render all twenty optimal tables as separate CSV files.
"""
import argparse,csv,json,re
from pathlib import Path
from collections import Counter
from itertools import product
from hashlib import sha256

root=Path(__file__).resolve().parent
H=(1,3,4,5,9)
N=14641
K=range(11)
M=list(product(K,repeat=4))
idx=dict(zip(M,range(N)))
zero=M[0]
def require(v,label):
    if not v:raise ValueError(label)
def load(n):return json.loads((root/n).read_bytes())
def mul(x,y):
    rows=(x[:2],x[2:]);cols=(y[::2],y[1::2])
    return tuple(sum(u*v for u,v in zip(r,c))%11 for r in rows for c in cols)
def add(x,y):return tuple((a+b)%11 for a,b in zip(x,y))
def rank(x):
    if x==zero:return 0
    return 1+int((x[0]*x[3]-x[1]*x[2])%11!=0)
def adj(x):
    tr=x[0]+x[3]
    return tuple(((tr if j in (0,3) else 0)-t)%11 for j,t in enumerate(x))
def scale(h,x):return tuple(a*h%11 for a in x)
sm={h:[idx[scale(h,x)] for x in M] for h in H}
J=[idx[adj(x)] for x in M]
ranks=[rank(x) for x in M]
orb=[min(sm[h][i] for h in H) for i in range(N)]

def seed_array(d):
    s=[None]*N;s[0]=0
    require(len(d['core'])==8 and len(d['pairs'])==1460,'seed counts')
    for x,z in d['core']+d['pairs']+[(b,a) for a,b in d['pairs']]:
        require(0<x<N and 0<z<N,'index')
        for h in H:
            i=sm[h][x]
            require(s[i] is None,'seed collision')
            s[i]=sm[h][z]
    require(sorted(s)==list(range(N)),'seed permutation')
    return [J[i] for i in s]

def unpack(k,F,P,S):
    src=((root/'Cross' if k=='Minimum' else root)/'Lean'/(k+'.lean')).read_text(encoding='utf8')
    for name,V in [('tab',F),('backF',F),('backP',P),('backS',S)]:
        text=src.split('def '+name+' : Table := fun n =>')[1].split('noncomputable def')[0]
        blocks=re.findall(r'0x([0-9a-f]+)',text)
        require(len(blocks)==11 and re.findall(r'n < (\d+)',text)==['6','3','1','2','4','5','9','7','8','10','11'],'pages')
        constants=list(enumerate(blocks))
        vals=[]
        for _,block in constants:
            n=int(block,16)
            for i in range(1331):
                n,a=divmod(n,16384)
                vals.append(a)
            require(not n,'overflow')
        if name=='tab':require(vals==F,'Lean function')
        else:require([vals[j] for j in V]==list(range(N)),name)
    if k in ('Record','Minimum'):
        s=[J[i] for i in F]
        for l in 'EG':
            text=src.split('def '+l+' : List ℕ := ')[1].splitlines()[0]
            require(json.loads(text)==[i for i in range(N) if s[s[i]]!=i and
                                     (l=='E' or ranks[i]==2)],'Lean bad '+l)

    if k=='Minimum':
        l=src.split('def W : List ℕ := ')[1].splitlines()[0]
        require(json.loads(l)==[i for i in range(N) if ranks[i]==1 and ranks[S[i]]==2],'Lean W')

def table(F,case,lean=None,stored=None,export=None):
    require(len(F)==N and F[0]==0 and all(type(i)==int and 0<=i<N for i in F),case)
    P=[idx[mul(x,M[y])] for x,y in zip(M,F)]
    S=[idx[add(x,M[y])] for x,y in zip(M,F)]
    for C in F,P,S:require(sorted(C)==list(range(N)),('permutation',case))
    require(all(ranks[i]==ranks[F[i]]==ranks[P[i]] for i in range(N)),'layers')
    for h in H:
        for i in range(N):
            j=sm[h][i]
            require(F[j]==sm[h][F[i]] and P[j]==sm[h*h%11][P[i]] and S[j]==sm[h][S[i]],'homogeneity')
    s=[J[i] for i in F]
    E=[i for i in range(N) if s[s[i]]!=i]
    cnt=Counter(ranks[i] for i in E)
    cycle=Counter();seen=set()
    for i in range(N):
        if i in seen:continue
        j=i;length=0
        while j not in seen:
            seen.add(j);j=s[j];length+=1
        require(j==i,'cycle')
        cycle[length]+=1
    if isinstance(case,tuple):
        require([cnt[2],cnt[1]]==[20,10],'sharp')
        for d,n,h in [(2,4,case[0]),(1,2,case[1])]:
            for i in E:
                if ranks[i]!=d:continue
                j=i
                for _ in range(n-1):
                    j=s[j];require(orb[j]!=orb[i],'period too short')
                require(s[j]==sm[h][i],('twist',case))
    if lean:unpack(lean,F,P,S)
    if stored or export:
        header='i f p sum x00 x01 x10 x11 f00 f01 f10 f11 p00 p01 p10 p11 s00 s01 s10 s11 rankX rankSum adjF adjF2 bad'.split()
        rows=[[i,F[i],P[i],S[i],*M[i],*M[F[i]],*M[P[i]],*M[S[i]],ranks[i],ranks[S[i]],s[i],s[s[i]],int(s[s[i]]!=i)] for i in range(N)]
        if stored:
            with (root/stored).open(encoding='utf-8',newline='') as f:
                reader=csv.reader(f)
                require(next(reader)==header and [list(map(int,r)) for r in reader]==rows,stored)
        if export:
            with export.open('w',encoding='utf8',newline='') as f:
                w=csv.writer(f,lineterminator='\n')
                w.writerow(header);w.writerows(rows)
    return dict(cardinalities=[len(set(c)) for c in (F,P,S)],homogeneous=len(H)*N,
                reverse_product=len({mul(M[y],x) for x,y in zip(M,F)}),
                cross=sum(ranks[i]==1 and ranks[S[i]]==2 for i in range(N)),
                unit=cnt[2],rank1=cnt[1],total=len(E),cycles=dict(sorted(cycle.items())),
                function_sha256=sha256(json.dumps(F,separators=(',',':')).encode()).hexdigest())

def baseline():
    F={zero:zero}
    def U(a,b,x,y):return (x*a%11,(x*a*y+b)%11,a,a*y%11)
    def line(x,y,c):
        col=(x,1) if x!=11 else (1,0)
        row=(1,-y) if y!=11 else (0,1)
        return tuple(c*u*v%11 for u in col for v in row)
    for a,b,x in product(range(1,11),range(1,11),K):
        d=pow(b,7,11)*pow(a,-1,11)%11
        F[a,x,0,b]=(b,x*d*pow(a,-1,11)%11,0,d)
        for y in K:F[U(a,b,x,y)]=U(b,d,1-y,x+y)
    for x,y,a in product(range(12),range(12),range(1,11)):
        i=(x+y)%2;r=a*(1+i)%11;v=y^1
        z=2*((x//2+y//2)%6)+(i+(1 if r in H else 0))%2
        den=1 if 11 in (y,v) else (v-y)%11
        F[line(x,y,a)]=line(v,z,r*pow(den,-1,11))
    require(len(F)==N and len({add(x,y) for x,y in F.items()})==9186,'formula')
    C={zero:zero};input_ids=[];image_ids=[];mult=[];reachable=set()
    with (root/'parent.csv').open(encoding='utf-8-sig') as stream:
        data=csv.reader(stream);next(data)
        for item in data:
            a=list(map(int,item));x=tuple(a[:4]);y=tuple(a[4:8]);c=a[8]
            input_ids.append(idx[x]);image_ids.append(idx[y]);mult.append(c)
            require(c in H,'coefficient')
            for h in H:
                xx=scale(h,x);yy=scale(h,y)
                require(xx not in C and yy==F[xx],'full baseline')
                C[xx]=scale(c,yy);reachable.add(orb[idx[add(x,yy)]])
    require(len(C)==len(set(C.values()))==len({mul(x,y) for x,y in C.items()})==N,'old columns')
    require(len({add(x,y) for x,y in C.items()})==14626,'old sums')
    require(set(orb)-reachable-{0}=={orb[input_ids[i]] for i in (2248,2381,2807)},'old gaps')
    return input_ids,image_ids,mult,[idx[C[x]] for x in M]

def all_tables(export=None,create=False):
    X,Y,A,C=baseline()
    results={}
    for k in (5,6):
        d=load(f'changes{k}.json');F=load(f'repair{k}.json')
        for i,x in enumerate(X):
            j,a=d.get(str(i),(i,A[i]))
            require(F[x]==sm[a][Y[j]],'actual scalar')
        name=f'repair{k}-rows.csv'
        stats=table(F,k,'Repair' if k==5 else None,None if create else name,
                    root/name if create else None)
        stats['function_orbits']=sum(orb[F[i]]!=orb[C[i]] for i in X)
        stats['product_orbits']=sum(orb[idx[mul(M[i],M[F[i]])]]!=orb[idx[mul(M[i],M[C[i]])]] for i in X)
        stats['row_changes']=sum(a!=b for a,b in zip(C,F))
        require((stats['function_orbits'],stats['product_orbits'],stats['row_changes'])==
                ((5,4,95) if k==5 else (6,0,120)),'distances')
        results['repair'+str(k)]=stats
    A=seed_array(load('seeds.json'))
    require(A==load('witness.json'),'record table')
    results['record']=table(A,(5,4),'Record',None if create else 'rows.csv',root/'rows.csv' if create else None)
    tables={(5,4):A}
    for key,seed in load('variants.json').items():
        h,t=map(int,key.split('-'))
        require((h,t) not in tables,'direct duplicate')
        tables[h,t]=seed_array(seed)
    for (h,t),F in list(tables.items()):
        reverse=(pow(h,-1,11),pow(t,-1,11))
        require(reverse not in tables,'inverse duplicate')
        G=[None]*N
        for i,f in enumerate(F):G[J[f]]=J[i]
        tables[reverse]=G
    require(set(tables)==set(product(H,H[1:])),'all twenty')
    rows={}
    for h,t in sorted(tables):
        tag=f'{h}-{t}'
        rows[tag]=table(tables[h,t],(h,t),export=export/(tag+'.csv') if export else None)
    require(len({z['function_sha256'] for z in rows.values()})==20,'distinct functions')
    results['twists']=rows
    joint={}
    for n,t in [('seeds',3),('second',4)]:
        f=seed_array(load('Cross/'+n+'.json'))
        if t==3:
            require(f==load('Cross/witness.json'),'joint witness')
            require(json.loads(json.dumps(table(f,(4,3),'Minimum','Cross/rows.csv')))==load('Cross/table.json'),'joint file')
        g=[None]*N
        for i,y in enumerate(f):g[J[y]]=J[i]
        for a,b,actual in ((4,t,f),(3,pow(t,-1,11),g)):
            tag=f'{a}-{b}'
            v=table(actual,(a,b),export=export/('sharp-'+tag+'.csv') if export else None)
            require(v['cross']==60,'minimum')
            sum_unit=0;events=Counter()
            for i,y in enumerate(actual):
                if ranks[i]==2:
                    sum_unit+=int(rank(add(M[i],M[y]))==1)
                if ranks[i]!=1:continue
                nil=lambda X:int((X[0]+X[3])%11==0)
                x=M[i];z=M[y];s=rank(add(x,z))==2
                u,w,p=nil(x),nil(z),nil(mul(x,z))
                require(u+w==p+2*s,'pointwise saturation')
                events[u,w,p,int(s)]+=1
            require(sum_unit==60 and events=={(1,1,0,1):60,(1,0,1,0):60,(0,1,1,0):60,
                                            (0,0,0,0):1260},'joint distribution')
            joint[tag]=v
    results['joint']=joint
    return results
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--export',type=Path)
    o=parser.parse_args().export
    if o:o.mkdir(parents=True,exist_ok=False)
    print(json.dumps(all_tables(o),indent=1))


