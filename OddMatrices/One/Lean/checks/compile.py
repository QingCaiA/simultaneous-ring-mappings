"""Build the nine supplemental Lean modules with existing mathlib dependencies.
No downloads. Run from the article root. Python 3.11 or later."""
from pathlib import Path
from hashlib import sha256
import os, sys, subprocess, argparse, tempfile, json
base = Path(__file__).resolve().parents[1]
checks = base / "checks"
conf = json.loads((checks / "report.json").read_text("utf-8"))
ap = argparse.ArgumentParser()
ap.add_argument("--lean", type=Path, required=True)
ap.add_argument("--packages", type=Path, required=True)
args = ap.parse_args()
lean = args.lean.resolve()
env = dict(os.environ, LEAN_NUM_THREADS="1", GIT_OPTIONAL_LOCKS="0")
def call(argv, wd):
    r = subprocess.run(argv, cwd=wd, env=env, encoding="utf-8", capture_output=True, check=False)
    if r.returncode or r.stderr:
        raise RuntimeError((argv, r.returncode, r.stdout[-1800:], r.stderr[-1800:]))
    return r.stdout.strip()
version = call([lean, "--version"], base)
if "4.19.0," not in version or "6caaee842e94" not in version:
    raise RuntimeError(version)
paths = []
for pkg,rev in conf["inputs"]["packages"].items():
    dep = (args.packages/pkg).resolve()
    if call(["git","rev-parse","HEAD"],dep)!=rev or call(["git","status","--porcelain","--untracked-files=no"],dep):
        raise RuntimeError(pkg)
    paths.append(dep/".lake/build/lib/lean")
with tempfile.TemporaryDirectory(dir=base) as temp:
    out=Path(temp).resolve()
    env.update(LEAN_PATH=os.pathsep.join(map(str,[out,*paths])),TEMP=temp,TMP=temp,TMPDIR=temp)
    common = [lean,"-j1","-DwarningAsError=true"]
    for name,(digest,_) in conf["modules"].items():
        file=base/(name+".lean")
        if sha256(file.read_bytes()).hexdigest()!=digest:raise RuntimeError(name+" source digest")
        call([*common, "-o",out/(name+".olean"),file.name],base)
        print("PASS",name,flush=True)
    audit=call([*common, "checks/Audit.lean"],base)
    if "END TYPES" not in audit or "sorryAx" in audit:raise RuntimeError("audit incomplete")
    replay=call([*common,"--run","checks/Replay.lean"],base)
    if "PASS" not in replay:raise RuntimeError(replay[-350:])
    print(replay.splitlines()[-1])