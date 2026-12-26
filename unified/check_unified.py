"""Compile unified's standalone files, then its import-based proofs and axiom audit."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess

root = Path(__file__).resolve().parent
base = sorted(root.glob("*.lean"), key=lambda p: -p.stat().st_size)
fusion = sorted((root / "fusion").glob("*.lean"))
lean = [os.environ.get("LEAN", "lean"), "-j2", "-R", str(root)]

with TemporaryDirectory(dir=root) as directory:
    env = dict(os.environ, LEAN_PATH=directory)

    def build(path):
        target = Path(directory, path.relative_to(root)).with_suffix(".olean")
        target.parent.mkdir(exist_ok=True)
        result = subprocess.run([*lean, "-o", target, path], env=env, stdout=subprocess.PIPE)
        if result.returncode or b"warning:" in result.stdout:
            print(result.stdout.decode("utf-8"))
        result.check_returncode()

    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(build, base))
    for path in fusion:
        build(path)

    modules = [".".join(p.relative_to(root).with_suffix("").parts) for p in base + fusion]
    audit = Path(directory, "Audit.lean")
    audit.write_text("import Lean\n" + "".join(f"import {m}\n" for m in modules)
                     + "private def modules : Array Lean.Name := #["
                     + ", ".join(f"`{m}" for m in modules) + "]\n" + """
open Lean
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut ts : Nat := 0
  let mut axiomFree : Nat := 0
  let mut used : Array Name := #[]
  let mut seen : Array Name := #[]
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let m := env.header.moduleNames[idx.toNat]!
    if !(modules.contains m) then continue
    if !seen.contains m then seen := seen.push m
    n := n + 1
    let ax ← Lean.collectAxioms name
    if info.isTheorem then
      ts := ts + 1
      if ax.isEmpty then axiomFree := axiomFree + 1
    for a in ax do
      if !used.contains a then used := used.push a
      unless [`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "unexpected dependency {name} {a}"
  unless seen.size == modules.size do throwError "missing modules {seen.size}"
  logInfo m!"modules {seen.size}, constants {n}, theorem entries {ts}, without axioms {axiomFree}, axioms {used}"
""", encoding="utf-8")
    subprocess.run([lean[0], audit], env=env, check=True)
