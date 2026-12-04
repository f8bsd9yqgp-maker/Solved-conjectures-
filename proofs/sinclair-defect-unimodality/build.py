"""Check all Sinclair Lean modules from an empty local build directory."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
import sys

src = Path(__file__).resolve().parent
out = Path(sys.argv[1]).resolve()
if not out.is_dir() or any(out.iterdir()):
    raise SystemExit("Provide an existing, empty output directory.")
files = {p.stem: p for p in src.glob("*.lean")}
deps = {
    k: set(re.findall(r"^import ((?:Sinclair|Defect)\w+)\s*$", p.read_text(), re.M))
    for k, p in files.items()
}
env = dict(os.environ, LEAN_PATH=f"{out}:{os.environ.get('LEAN_PATH', '')}")

def check(k):
    return subprocess.run(
        ["lean", "--root=" + str(src), "-o", str(out / (k + ".olean")), str(files[k])],
        env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )

with ThreadPoolExecutor(max_workers=int(os.environ.get("SINCLAIR_JOBS", "4"))) as jobs:
    done = set()
    while len(done) < len(files):
        ready = sorted(k for k in files if k not in done and deps[k] <= done)
        if not ready:
            raise SystemExit("Missing module or circular dependency.")
        for k, result in zip(ready, jobs.map(check, ready)):
            print(f"[{k}]\n{result.stdout}", end="", flush=True)
            if result.returncode or "sorryAx" in result.stdout or "uses 'sorry'" in result.stdout:
                raise SystemExit(f"Lean check failed: {k}")
            if k == "DefectFinal":
                target = re.search(
                    r"'SinclairDefect\.sinclair_conjecture_C_false' depends on axioms: \[([^\]]*)\]",
                    result.stdout,
                )
                allowed = {"propext", "Classical.choice", "Quot.sound"}
                if not target or set(target.group(1).split(", ")) - allowed:
                    raise SystemExit("Missing final theorem axiom report or unexpected axiom.")
            done.add(k)
print(f"Clean build succeeded: {len(done)} files.")
