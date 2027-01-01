"""Check the local criterion in odd characteristic, with two different enumerations."""
from arithmetic import check, arithmetic, ROOT
import json
def compare(q):
    if q==27:
        A,M=arithmetic(q); neg=[r.index(0) for r in A]
        plus=lambda a,b:A[a][b]; mul=lambda a,b:M[a][b]; minus=lambda a:neg[a]
        inv=lambda a:M[a].index(1)
    else:
        check(q%4==3 and all(q%i for i in range(2,int(q**.5)+1)))
        plus=lambda a,b:(a+b)%q; mul=lambda a,b:a*b%q
        minus=lambda a:-a%q;inv=lambda a:pow(a,-1,q)
    def P(*x):
        v=1
        for i in x:v=mul(v,i)
        return v
    def sub(a,b):return plus(a,minus(b))
    def sq(a):return mul(a,a)
    two=plus(1,1);four=sq(two);six=plus(two,four)
    H=sorted(set(map(sq,range(1,q))))
    rt={sq(h):h for h in H}
    check(len(rt)==len(H) and set(rt)==set(H) and minus(1) not in H)
    data={};exc=[]
    for h in H:
        by_t={}; bad=h==1 or plus(sub(sq(h),mul(six,h)),1)==0
        if bad:exc.append(h)
        for l in H:
            a0=plus(1,sq(l)); c0=plus(sq(h),sq(l))
            b0=mul(h,l);s=plus(h,l);r=plus(1,l)
            a=mul(a0,sq(s));b=P(four,b0,r,s);c=P(h,sq(r),c0)
            rs=minus(inv(P(l,s)))
            roots=[u for u in H if plus(sub(P(a,u,u),mul(b,u)),c)==0] if mul(r,rs) in H else []
            old=set()
            if len(roots)==2:
                u,v=roots
                old={(u,v),(v,u)}
            d=mul(h,sub(P(four,h,l,l),mul(a0,c0)))
            if h==l:
                check(d==minus(P(two,h,h,h,sq(sub(h,1)))))
            if plus(sub(sq(h),mul(six,h)),1)==0:
                check(d==minus(P(h,sq(plus(sq(l),h)))))
            if sq(l)==h:
                check(d==minus(mul(sq(h),sq(sub(h,1)))))
            if (q,h,l)==(43,9,9):check(sorted(roots)==[6,35])
            nxt=set()
            if d in H and minus(mul(r,inv(s))) in H:
                for w in (rt[d],minus(rt[d])):
                    z=mul(plus(mul(two,b0),w),inv(a0))
                    zz=mul(sub(mul(two,b0),w),inv(a0))
                    if minus(z) in H and minus(zz) in H:
                        u=P(z,r,inv(s));v=P(zz,r,inv(s))
                        nxt.add((u,v))
                        t=mul(v,inv(u))
                        check(t in H and t!=1)
                        by_t.setdefault(t,set()).add((l,w))
            check(nxt==old,q,h,l,old,nxt)
        for t,pairs in by_t.items():
            check(len(pairs)==2)
            for l,w in pairs:
                check((mul(h,inv(l)),P(h,w,inv(sq(l)))) in pairs and sq(l)!=h)
        check(not bad or not by_t)
        data[h]=sorted(by_t)
    summary=dict(excluded=exc,counts={h:len(v) for h,v in data.items()},total=sum(map(len,data.values())))
    if q<=47:summary['local']=data
    if q in (43,47):
        doc=json.loads((ROOT/'data'/f'sharp{q}.json').read_bytes())
        check(doc['t'] in data[doc['h']])
    return summary
if __name__=='__main__':
    cases={q:compare(q) for q in (7,11,19,23,27,31,43,47,59,67,71,79,83,103,127,163,211,251)}
    print(json.dumps(cases,indent=1))
