"""Run the formal checks and optionally capture the successful transcript."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8")

if sys.argv[1:] not in ([], ["--record"]):
    raise SystemExit("usage: python verify.py [--record]")

lines = []


def log(s):
    print(s, flush=True)
    lines.append(s)


def check(*args):
    log("$ " + " ".join(args))
    p = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    body = p.stdout.decode("utf-8", errors="replace").replace("\r\n", "\n").rstrip()
    log(body)
    if p.returncode:
        raise SystemExit(p.returncode)
    log("exit 0\n")
    return body


source = [Path("Simultaneous.lean"), *sorted(Path("Simultaneous").glob("*.lean"))]
inputs = source + [Path(s) for s in ("Audit.lean", "Replay.lean", "lean-toolchain",
                                    "lakefile.toml", "lake-manifest.json", "verify.py")]


def digests():
    return [hashlib.sha256(p.read_bytes()).hexdigest() + "  " + p.as_posix() for p in inputs]


initial = digests()
audit = Path("Audit.lean").read_text(encoding="utf-8")
thms = []
for p in source:
    s = p.read_text(encoding="utf-8")
    if re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|partial|native_decide|"
                 r"ofReduceBool|ofReduceNat|implemented_by|extern|run_tac|run_cmd|proof_wanted|implementedBy|trustCompiler)\b", s):
        raise SystemExit(f"unexpected construct in proof file {p}")
    thms.extend(re.findall(r"^theorem\s+(\S+)", s, flags=re.M))
if not thms or sorted(thms) != sorted(re.findall(
        r"^#print axioms Simultaneous\.(\S+)", audit, flags=re.M)):
    raise SystemExit("Audit.lean does not match the public theorem list")
log(f"Source scan passed for {len(source)} modules and {len(thms)} public theorems.")
for pkg in json.loads(Path("lake-manifest.json").read_text(encoding="utf-8"))["packages"]:
    folder = ".lake/packages/" + pkg["name"]
    actual = check("git", "-C", folder, "rev-parse", "HEAD").strip()
    if actual != pkg["rev"]:
        raise SystemExit("dependency mismatch: " + folder)
    if check("git", "-C", folder, "status", "--porcelain", "--untracked-files=no").strip():
        raise SystemExit("modified dependency: " + folder)
version = check("lake", "env", "lean", "--version")
if "version 4.19.0," not in version:
    raise SystemExit("use the pinned toolchain")
check("lake", "build")
output = check("lake", "env", "lean", "-DwarningAsError=true", "Audit.lean")
n = re.search(r"PASS transitive axiom audit for (\d+) declarations", output)
if n is None:
    raise SystemExit("missing axiom summary")
for name in thms:
    if f"'Simultaneous.{name}'" not in output:
        raise SystemExit(f"no axiom output for {name}")
replay = check("lake", "env", "lean", "-DwarningAsError=true", "--run", "Replay.lean")
if f"PASS kernel replay, {len(source)} modules, {n[1]} declarations," not in replay:
    raise SystemExit("incomplete replay or mismatched counts")
for p in source:
    module = ".".join(p.with_suffix("").parts)
    if f"{module}  " not in replay:
        raise SystemExit(f"module missing from replay: {module}")
if initial != digests():
    raise SystemExit("inputs changed during verification")
log("SHA-256 of verification inputs\n" + "\n".join(initial))
log("PASS all checks")
if "--record" in sys.argv:
    path = Path("verification/check.txt")
    path.parent.mkdir(exist_ok=True)
    path.write_bytes(("\n".join(lines) + "\n").encode("utf-8"))
