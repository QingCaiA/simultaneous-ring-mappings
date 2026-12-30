"""Recreate the second witness. Requires a local build of cover.c.
Usage: python -B tight_search.py path-to-library > rebuilt.json
Receives no table. Print progress to stderr, the final seeds to stdout.
"""
import array
import ctypes as c
import json
from pathlib import Path
import sys

from construct import L, R, M, H, J, p, s, unit, scale, info


def main():
    if len(sys.argv)!=2:
        raise SystemExit('Supply the path to the compiled cover library.')
    lib = c.CDLL(str(Path(sys.argv[1]).resolve()))
    pointer = c.POINTER(c.c_int)
    lib.solve.argtypes = [c.c_int,c.c_int,pointer,pointer,c.c_int,c.c_uint,pointer]
    lib.solve.restype = c.c_int
    gl = [1845,2365,1273,1599]
    core = list(zip(gl,gl[1:]+[scale(2,gl[0])]))
    core += [(13,24),(24,scale(2,13)),(345,345),(346,346)]
    inputs = set(L)-{R[x] for x,z in core}
    prods = {x for x in L if J[x]==x}-{J[p(x,z)] for x,z in core}
    sums = {x for x in L if J[x]==x}-{J[s(x,z)] for x,z in core}
    info('remaining resources',len(inputs),len(prods),len(sums))
    ids = [{t:i+off for i,t in enumerate(sorted(w))} for w,off in
           [(inputs,0),(prods,len(inputs)),(sums,len(inputs)+len(prods))]]
    maps = [[v.get(x,-1) for x in M] for v in ids]
    sg = [int(j<2 and not unit[x]) for j,w in enumerate(ids) for x in w]
    mat, vals = array.array('i'),array.array('i')
    zs = [z for z in M if R[z] in inputs]
    for x in sorted(inputs):
        for z in zs:
            if x>=R[z] or unit[x]!=unit[z]:
                continue
            u = maps[1][J[p(x,z)]]
            if u<0:
                continue
            w = maps[2][J[s(x,z)]]
            if w<0:
                continue
            mat.extend((maps[0][x],maps[0][R[z]],u,w))
            vals.append(x*2401+z)
    info('candidate rows',len(vals),'singular priorities',sum(sg))
    buf = (c.c_int*len(mat)).from_buffer(mat)
    mask = (c.c_int*len(sg))(*sg)
    out = (c.c_int*460)()
    for i in (1,2):
        j = lib.solve(len(sg),len(vals),buf,out,60000,i,mask)
        info('seed, status, max nonempty depth, nonempty calls',i,j,out[0],out[1])
        if j<0:
            raise RuntimeError('bounds exceeded')
        if j==1:
            pairs = [divmod(vals[t],2401) for t in out[2:2+len(sg)//4]]
            f = {0:0}
            for x,z in core+pairs+[(z,x) for x,z in pairs]:
                for h in H:
                    f[scale(h,x)] = scale(h,z)
            if any(len(set(col))!=2401 for col in
                   (f,f.values(),[p(x,f[x]) for x in M],[s(x,f[x]) for x in M])):
                raise RuntimeError('incomplete cover')
            info('all exceptions',sum(f[f[x]]!=x for x in M))
            print(json.dumps(dict(core=core,pairs=pairs,seed=i),indent=1))
            return
    raise RuntimeError('branch exhausted')


if __name__=='__main__':
    main()
