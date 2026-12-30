"""Four more tables make the next crossing value attainable in every sharp profile."""
import json,zipfile,argparse
from pathlib import Path
import audit
root=Path(__file__).resolve().parent
def run(scratch=None):
    import build as b
    import extend
    b.setup(19)
    archive=root/'next19.zip'
    items=[(h,t,0,0) for h in (7,9) for t in (9,17)]
    if scratch:
        lib=b.library(19,scratch.resolve())
        with zipfile.ZipFile(scratch/'next19.zip','w',compression=zipfile.ZIP_DEFLATED) as pack:
            for pr in items:
                for j in range(1,51):
                    d=extend.extend(lib,pr,j,True,True)
                    if d:
                        pack.writestr('h%02d-t%02d.json'%pr[:2],json.dumps(d,separators=(',',':')))
                        break
                else:raise ValueError(pr)
        archive=scratch/'next19.zip'
    audit.setup(19);ans=[];seen=set()
    with zipfile.ZipFile(archive) as pack:
        for name in sorted(pack.namelist()):
            d=json.loads(pack.read(name));pr=tuple(d['params'])
            b.require(d['q']==19 and pr in items,'parameters')
            s=audit.arrows(d)
            import lift
            core=b.core(*pr)
            rank=lift.construct(core)
            b.require([list(z) for z in core]==d['core'] and [list(z) for z in rank]==d['pairs'][:len(rank)],'rank')
            for inv in (False,True):
                h,t=pr[:2]
                if inv:h,t,s=b.inv(h),b.inv(t),audit.reverse(s)
                rec=audit.verify(s,h,t,198);rec.update(source=name,inverse=inv)
                ans.append(rec);seen.add((h,t))
                print('PASS extra',h,t,flush=True)
    audit.check(len(ans)==8 and seen=={r[:2] for r in audit.quadratics()},'coverage')
    return ans
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--build',type=Path)
    a=p.parse_args();r=run(a.build)
    if a.build:(a.build/'next19.json').write_text(json.dumps(r,indent=1),encoding='utf8')
    else:audit.check(r==json.loads((root/'evidence'/'next19.json').read_bytes()),'report')
