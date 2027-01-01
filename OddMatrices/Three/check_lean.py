"""Rebuild the four conditional modules against an existing Lean / Mathlib cache."""
from pathlib import Path
import argparse,os,subprocess,json,tempfile
p=argparse.ArgumentParser()
p.add_argument('--lean',required=True,type=Path,help='path to Lean 4.19.0 executable')
p.add_argument('--packages',required=True,type=Path,help='directory of the built Lake packages')
a=p.parse_args()
lean=a.lean.resolve(strict=True)
cwd=Path(__file__).resolve().parent/'Lean'
deps=json.loads((cwd/'dependencies.json').read_text(encoding='utf-8'))
env=os.environ.copy()
for key in ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT'):
    env.pop(key,None)
def run(*args):
    subprocess.run([lean,'-j1','-DwarningAsError=true',*args],cwd=cwd,env=env,check=True)
version=subprocess.check_output([lean,'--version'],cwd=cwd,env=env,text=True)
if '4.19.0,' not in version:raise ValueError(version)
print(version.strip(),flush=True)
with tempfile.TemporaryDirectory() as t:
    out=Path(t)
    paths=[out]+[(a.packages.resolve()/name/'.lake/build/lib/lean') for name in deps]
    env['LEAN_PATH']=os.pathsep.join(map(str,paths))
    for name in ('Original','FiniteHall','Switch','Main'):
        run('-o',out/(name+'.olean'),name+'.lean')
        print(name,'OK',flush=True)
    test=out/'Axioms.lean'
    test.write_text('import Main\n#print axioms Joint.joint\n#print axioms Joint.original\n',encoding='utf-8')
    run(test)
