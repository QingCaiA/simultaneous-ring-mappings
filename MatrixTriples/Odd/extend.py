"""Rebuild a complete table after fixing the rank-one pairs.
The restricted searches are sufficient tests. A timeout has no mathematical meaning.
"""
from pathlib import Path
import sys,json,time,ctypes as ct,argparse
import build as b
import lift
def extend(lib,pr,seed,pattern=True,quiet=False):
    q=b.q;c=b.core(*pr)
    tail=1350 if q==23 else 900
    if pattern:r=lift.construct(c);stats=[]
    else:
        r,sr=b.search(lib,c,1,seed,15000,45)
        if not r:return
        stats=[sr]
    a=b.prefix(lib,c+r,tail,seed)
    for mode,budget,tries in [(6,5000,500),(5,13000,160)]:
        base=c+r+a if mode==6 else c+r+a+d
        X,P,S=b.free(base,0);stat=(ct.c_int*8)();out=(ct.c_int*(3*len(P)))()
        if mode==5:b.require(all(b.mat(x)[2]==0 for x in X+P+S),'upper')
        res=lib.search(mode,len(X),len(P),len(S),*b.arrays(X,P,S),out,stat,budget,seed,tries)
        if not quiet:print('layer',mode,res,stat[:],flush=True)
        b.require(res>=0,'capacity')
        if not res:return
        stats.append(stat[:])
        pairs=b.decode(out[:3*res])
        if mode==6:d=pairs
    sol=dict(q=q,params=pr,tail=tail,fast=seed,stats=stats,core=c,pairs=r+a+d+pairs)
    if pattern:sol.update(pattern=True)
    return sol
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--dest',type=Path,required=True)
    a=p.parse_args();out=a.dest.resolve()
    for q,opts in [(19,[(7,9,5,1),(1,4,0,0)]),(23,[(1,2,0,0)])]:
        b.setup(q);lib=b.library(q,out)
        for pr in opts:
            for seed in range(1,36):
                sol=extend(lib,pr,seed)
                if sol:
                    (out/f'p{q}-{pr[0]}.json').write_text(json.dumps(sol),encoding='utf8')
                    print('found',q,pr,seed,flush=True)
                    break
            else:raise ValueError('search missed')
