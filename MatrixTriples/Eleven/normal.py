"""Independent enumeration of all normalized 4+2 exceptional configurations for q=11.
Try every invertible T up to simultaneous H-scaling. Do not impose a sum pairing in advance.
"""
from itertools import product
from collections import Counter
import json

Q=11
H=(1,3,4,5,9)
M=list(product(range(Q),repeat=4))
def code(a,b,c,d):return 1331*(a%Q)+121*(b%Q)+11*(c%Q)+d%Q
scale={h:[code(a*h,b*h,c*h,d*h) for a,b,c,d in M] for h in range(Q)}
adj=[code(d,-b,-c,a) for a,b,c,d in M]
det=[(a*d-b*c)%Q for a,b,c,d in M]
orb=[min(scale[h][i] for h in H) for i in range(len(M))]
jlabel=[orb[w] for w in adj]
def add(x,y):
    a,b,c,d=M[x];s,t,u,v=M[y]
    return code(a+s,b+t,c+u,d+v)
def mult(x,y):
    a,b,c,d=M[x];s,t,u,v=M[y]
    return code(a*s+b*u,a*t+b*v,c*s+d*u,c*t+d*v)

def run():
    units=[i for i in range(len(M)) if det[i] and orb[i]==i]
    if len(units)!=2640:raise ValueError('unit classes')
    count=Counter();hits=Counter();sharp=Counter()
    def nil(i):
        return int((M[i][0]+M[i][3])%Q==0)
    for a,d,v in product(H,range(1,11),H):
        A=code(a,0,0,-a);B=code(0,1,d,0);C=code(0,-v,d*v,0)
        for w in units:
            x=mult(A,w);y=mult(B,w);z=mult(C,w)
            S0=add(x,adj[y]);S1=add(y,adj[w]);S2=add(w,adj[z])
            for h in H:
                count['forms']+=1
                S=[S0,S1,S2,add(z,scale[h][adj[x]])]
                L={orb[m] for m in S}
                if len(L)!=4 or 0 in L or any(adj[m]==m for m in S):
                    count['zero_repeat_or_scalar']+=1
                    continue
                out=[m for m in S if jlabel[m] not in L]
                if len(out)!=2:
                    count['unpaired_'+str(len(out))]+=1
                    continue
                count['unpaired_2']+=1
                # Start at the rank-one input whose sum is in H*J(out[0]).
                # Overall H scaling makes that sum exactly J(out[0]).
                U,V=out
                for b in H:
                    dV=scale[b][V]
                    for t in H[1:]:
                        i=scale[pow(t-1,-1,Q)][add(dV,scale[10][adj[U]])]
                        j=adj[add(adj[U],scale[10][i])]
                        if not i or not j or det[i] or det[j] or orb[i]==orb[j]:continue
                        k=scale[t][i]
                        p1=mult(i,adj[j]);p2=mult(j,adj[k])
                        if not p1 or jlabel[p1]!=orb[p2] or orb[p1]==orb[p2]:continue
                        if add(i,adj[j])!=adj[U] or add(j,adj[k])!=adj[dV]:
                            raise ValueError('twist equations')
                        hits[h,t]+=1
                        score=int(det[U]!=0)+int(det[V]!=0)+nil(p1)-nil(i)-nil(j)
                        if score<0:raise ValueError("inequality")
                        if score==0:
                            sharp[h,t]+=1
                            count["sharp_nil_"+str(nil(i)+nil(j))]+=1
    return dict(count=dict(count),sharp=[[sharp[h,t] for t in H[1:]] for h in H],H=H,t=H[1:],hits=[[hits[h,t] for t in H[1:]] for h in H])

if __name__=='__main__':print(json.dumps(run(),indent=1))


