"""Check that the exact rank-one construction in lift.py occurs inside each family.
Check local cores, direct and inverse profiles, and the Lean sign-table payload.
"""
from pathlib import Path
from collections import Counter
import json,re,zipfile,argparse
import build as b
import lift
from build import require,det,add,mul,J,tr,scale
root=Path(__file__).resolve().parent
def check_templates():
    src=(root/'Lean/Patterns.lean').read_text('utf8').split('def table (n : ℕ)',1)[1].split('theorem checked',1)[0]
    ls=[json.loads(x) for x in re.findall(r'^\[.*?\]',src,re.M)]
    require(len(ls)==117 and ls[-1]==[],'patterns')
    matched=set()
    def bits(n,size):return [1-2*((n>>i)&1) for i in range(size)]
    for n,rows in enumerate(ls[:-1]):
        def unpack(r):
            u=[]
            for i in range(5):u.append(r%5);r//=5
            require(0<=r<8,'width')
            return u+bits(r,3)
        decoded=[unpack(v) for v in rows]
        if n>=52:
            sig=tuple(bits(n-52,6))
            require(decoded==[[i,4,4,j,k,a,d,c] for i,j,k,a,d,c in lift.stars[sig]],'star')
            continue
        k=0 if n<4 else 1 if n<20 else 2
        U,V,a,d,f=bits(n-[0,4,20][k],5)
        key=(U,V,k,a,d,a*d if k<2 else -a*d*U*V,f if k==2 else 0)
        rec=lift.inside[key];matched.add(key)
        require(len(rec)==len(rows),'length')
        for (x,z,p,s),(i,j,l,r,h,A,B,C) in zip(rec,decoded):
            require(x==['x',i,j,A] and z==['x',l,r,B],'inputs')
            require(p==['p',min(i,l),max(i,l),A*B if i!=l else 0],'product')
            if i==j and l==r:require(s is None,'deferred')
            else:require(s==['s',min(j,h),max(j,h),C if j!=h else 0],'sum')
    require(len(matched)==52 and len(lift.stars)==64,'coverage')
def check_family(q):
    b.setup(q)
    profiles=[];n=0;classes=Counter();upper=[]
    data=[]
    with zipfile.ZipFile(root/f'family{q}.zip') as pack:
        for name in sorted(pack.namelist()):
            d=json.loads(pack.read(name))
            h,t,l,u=d['params'];n+=1
            c=b.core(h,t,l,u);r=lift.construct(c)
            require(d['pattern'] and [list(x) for x in c]==d['core'] and [list(x) for x in r]==d['pairs'][:len(r)],name)
            sx=[add(x,J(z)) for x,z in c]
            X,P,S=b.free(c+r,0);debt=sum(not det(i) for i in S)
            require(all(det(x) for x in X+P),'ranks')
            h1,t1=b.inv(h),b.inv(t)
            if u:
                require(sx[2]==scale(J(sx[0]),l) and not tr(sx[1]) and not tr(sx[3]),'opposite')
                profiles.extend([(h,t,l,u),(h1,t1,b.inv(l),u*h1%q*t%q)])
            else:
                require(all(tr(i) for i in c[4]) and tr(mul(c[4][0],J(c[4][1]))),'four lines')
                require(bool(det(sx[0]))==(h!=1),'singular')
                if h==1:require(scale(J(sx[0]),tr(c[4][0]))==scale(c[4][0],tr(sx[0])),'same projective line')
            count=q+1 if u else q+3
            require(debt==count//2-int(h==1),'debt')
            classes[debt]+=1
            # The number of upper triangular pairs is read back from actual inputs.
            last=0
            for x,z in reversed(d['pairs'][len(r):]):
                if b.mat(x)[2] or b.mat(z)[2]:break
                last+=1
            upper.append(last)
            data.append(dict(file=name,seed=d['fast'],rank=len(r),remaining=len(P),debt=debt,upper=last))
    # Recover the inverse roots independently from the coefficient polynomial.
    target=set(b.third())
    require({r[:3] for r in profiles}=={z[:3] for z in target},'lambda coverage')
    require(set(profiles)==target,'all ordered roots')
    return dict(q=q,files=n,matching=sorted(target),debt=dict(classes),upper_range=[min(upper),max(upper)],data=data)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--out',type=Path)
    args=p.parse_args()
    check_templates()
    r=[check_family(q) for q in (19,23)]
    print('PASS 116 patterns',[(v['q'],v['files'],v['debt'],v['upper_range']) for v in r])
    if args.out:args.out.write_text(json.dumps(r,indent=1),encoding='utf8')
