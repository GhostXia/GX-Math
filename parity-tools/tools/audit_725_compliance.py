"""
parity-tools/tools/audit_725_compliance.py

Audits every `.lean` module in `GX-Math/parity-tools/` against:
1. Live Lean 4.36.0 kernel compilation (`lean.exe`, asserting 0 errors, 0 warnings, 0 `sorryAx`,
   and only `ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}`);
2. ProofMesh-Bench-725's official static Lean kit checker
   (`kb/scripts/check_lean_kit.py::check_meta_and_consumer`), generating a deterministic
   in-memory/temporary or saved 725-compatible `meta.json` per module and verifying
   source size, UTF-8, symlink hygiene, standard axioms, and zero conditional constant hits
   (`EffectiveABC`, `ClassicalABC`, `SharpHigherABC`, `ERH`, `GRH`).
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Dict, List, Set, Tuple

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_LINE_RE = re.compile(r"^'([^']+)' depends on axioms: \[(.*)\]$")
NO_AXIOM_LINE_RE = re.compile(r"^'([^']+)' does not depend on any axioms$")


def load_check_lean_kit(bench_root: Path):
    mod_path = bench_root / "kb" / "scripts" / "check_lean_kit.py"
    if not mod_path.is_file():
        raise FileNotFoundError(f"Could not find check_lean_kit.py at {mod_path}")
    spec = importlib.util.spec_from_file_location("bench725_check_lean_kit", mod_path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules["bench725_check_lean_kit"] = mod
    spec.loader.exec_module(mod)
    return mod


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_lean_and_extract_axioms(lean_bin: Path, lean_file: Path) -> Tuple[int, str, List[str], Set[str]]:
    proc = subprocess.run([str(lean_bin), str(lean_file)], capture_output=True, encoding="utf-8")
    combined = (proc.stdout or "") + ("\n" + proc.stderr if proc.stderr else "")
    # Collapse multi-line `#print axioms` output before parsing
    normalized = re.sub(r",\s*\n\s*", ", ", combined)
    decls: List[str] = []
    axioms: Set[str] = set()
    for raw_line in normalized.splitlines():
        line = raw_line.strip()
        m1 = AXIOM_LINE_RE.match(line)
        if m1:
            decls.append(m1.group(1))
            for ax in m1.group(2).split(","):
                ax = ax.strip()
                if ax:
                    axioms.add(ax)
            continue
        m2 = NO_AXIOM_LINE_RE.match(line)
        if m2:
            decls.append(m2.group(1))
    return proc.returncode, combined.strip(), decls, axioms


def main() -> int:
    default_tools = Path(__file__).resolve().parents[1]
    default_bench = Path(os.environ.get("PROOFMESH_BENCH_725", str(default_tools.parents[1] / "ProofMesh-Bench-725")))
    default_lean = Path(os.environ.get("LEAN_BIN", "lean"))
    parser = argparse.ArgumentParser(description="Audit parity-tools Lean modules against 725 check_lean_kit.py.")
    parser.add_argument("--tools-root", type=Path, default=default_tools)
    parser.add_argument("--bench-root", type=Path, default=default_bench)
    parser.add_argument("--lean-bin", type=Path, default=default_lean)
    args = parser.parse_args()

    checker = load_check_lean_kit(args.bench_root)
    lean_files = sorted(args.tools_root.glob("*.lean"))
    if not lean_files:
        print(f"No .lean files found in {args.tools_root}", file=sys.stderr)
        return 1

    git_head = subprocess.run(
        ["git", "-C", str(args.tools_root.parent), "rev-parse", "HEAD"],
        capture_output=True,
        text=True,
    )
    commit_sha = git_head.stdout.strip() if git_head.returncode == 0 and git_head.stdout.strip() else "0" * 40

    print(f"=== ProofMesh-Bench-725 Compliance & Kernel Audit ({len(lean_files)} Lean modules, HEAD={commit_sha[:7]}) ===")
    failures = 0
    summary_rows: List[Dict[str, object]] = []

    for lf in lean_files:
        rc, output, decls, axioms = run_lean_and_extract_axioms(args.lean_bin, lf)
        bad_axioms = sorted(axioms - ALLOWED_AXIOMS)
        has_warning = "warning:" in output.lower()

        try:
            source = checker._strip_lean_comments(lf.read_text(encoding="utf-8"))
        except ValueError as exc:
            print(f"  [FAIL] {lf.name}: {exc}")
            failures += 1
            continue
        # Modules use one fully qualified name per command. Lean may reorder reports.
        requested = re.findall(r"(?m)^[ \t]*#print\s+axioms\s+(\S+)", source)
        if not requested or sorted(requested) != sorted(decls):
            print(f"  [FAIL] {lf.name}: missing or mismatched #print axioms reports "
                  f"(requested={requested}, reported={decls})")
            if output:
                print(output)
            failures += 1
            continue

        # Build a 725-compatible meta.json in the same directory temporarily to invoke
        # check_lean_kit.check_meta_and_consumer verbatim without leaving stray files.
        meta = {
            "schema_version": 1,
            "kit_name": f"gx-math-parity-tools-{lf.stem.lower()}",
            "status": "machine_verified_statement_pending",
            "upstream_repo": "GhostXia/GX-Math",
            "commit_sha": commit_sha,
            "slot_id": "v4.36.0_pure-zero-dep",
            "lean_toolchain": "leanprover/lean4:v4.36.0",
            "reference_pattern": "ProofMesh#828",
            "consumer_file": lf.name,
            "source_sha256": sha256_file(lf),
            "declaration": decls[0],
            "declarations_verified": decls,
            "dependency_tier": "unconditional",
            "declared_constants": decls,
            "axioms_observed": sorted(axioms),
            "checks_required": {
                "downstream_import_and_call": False,
                "print_axioms_standard_only": True,
                "constant_reachability_check": True,
                "statement_scope_audit_ref": None,
            },
            "forbidden_conditional_constants": [
                "EffectiveABC",
                "ClassicalABC",
                "SharpHigherABC",
                "ERH",
                "GRH",
            ],
        }

        with tempfile.NamedTemporaryFile(
            mode="w",
            suffix="-meta.json",
            dir=args.tools_root,
            delete=False,
            encoding="utf-8",
        ) as tf:
            json.dump(meta, tf, indent=2)
            tmp_meta = Path(tf.name)
        try:
            kit_errs = checker.check_meta_and_consumer(tmp_meta, root_dir=args.tools_root)
        finally:
            tmp_meta.unlink(missing_ok=True)

        ok = (rc == 0) and (not has_warning) and (not bad_axioms) and (not kit_errs)
        status = "PASS" if ok else "FAIL"
        if not ok:
            failures += 1

        ax_str = ", ".join(sorted(axioms)) if axioms else "NONE (0 axioms)"
        print(
            f"  [{status}] {lf.name:<28s} | decls={len(decls):2d} | "
            f"size={lf.stat().st_size:5d}B | axioms=[{ax_str}]"
        )
        if not ok:
            if rc != 0:
                print(f"         lean exit code = {rc}\n{output}")
            if has_warning:
                print(f"         warnings detected:\n{output}")
            if bad_axioms:
                print(f"         non-standard axioms: {bad_axioms}")
            for ke in kit_errs:
                print(f"         check_lean_kit error: {ke}")

        summary_rows.append(
            {
                "file": lf.name,
                "ok": ok,
                "decls": len(decls),
                "axioms": sorted(axioms),
                "size_bytes": lf.stat().st_size,
            }
        )

    passed = len(lean_files) - failures
    print(f"=== Result: {passed}/{len(lean_files)} modules passed 725 check_lean_kit + Lean 4.36.0 kernel audit ===")
    return 0 if failures == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
