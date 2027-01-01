"""Re-expand every input and verify the same F pointwise, independently of the search."""
from matrix import Verify, ROOT, check
from pathlib import Path
import json,sys
def main(name):
    doc=json.loads((ROOT/'data'/f'{name}.json').read_bytes())
    q=doc['q']; v=Verify(q)
    if name=='seed19':
        f=v.fill(doc['core'],doc['pairs']); summary={}
    else:
        f,summary=v.bulk(doc,[])
    report=dict(q=q,**summary,**v.audit(f))
    if name.startswith('sharp'):
        check(2*report['cross']==q*q-1)
    return report

if __name__=='__main__':
    for item in sys.argv[1:] or ['seed19','bulk19','bulk23','bulk27','bulk31','bulk43','sharp43','sharp47']:
        print(item,json.dumps(main(item)),flush=True)
