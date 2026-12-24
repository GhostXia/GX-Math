"""
parity-tools/tools/obs_ablation_finder.py

Automated Discovery, Ablation & Lean 4 Kernel Certificate Compiler for
Arithmetic Observability & Nonlinear Moment-Kernel Theory.
Zero external dependencies (pure Python 3 standard library, exact `fractions.Fraction`).

What it does:
1. Given an even integer N (default 60; also supports 146, etc.), forms the prime
   candidate set P = {p < N : p prime} and divisibility observable rows
   r_d(p) = 1_{d | (N - p)} for d in a chosen modulus list D_obs, with target
   t(p) = 1_{(N - p) is prime}.
2. Computes the EXACT rational nullspace basis of O (the Aliasing Kernel ker(O))
   via exact Fraction Gauss-Jordan RREF.
3. Extracts a minimal exact integer target-splitting alias perturbation delta in ker(O)
   with <target, delta> != 0, splits it into non-negative distributions f, g >= 0
   with f - g = delta so O*f = O*g yet <target, f> != <target, g>.
4. Checks nonlinear moment-lift separation (quadMoment(f) != quadMoment(g), or
   shifted-baseline quadMoment(f + 1) != quadMoment(g + 1) to guarantee strict
   separation on non-negative integer distributions!).
5. Scans candidate extra composite/prime divisors d_extra to find which single
   observable breaks the alias witness (<r_{d_extra}, delta> != 0).
6. Emits a standalone, zero-dependency, zero-`sorry` Lean 4.36.0 certificate file
   (`ObservabilityCerts.lean`) and optionally verifies it with `lean.exe` (`--verify-lean`).
"""

from __future__ import annotations

import argparse
import math
import os
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Tuple


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def exact_rref_nullspace(matrix: List[List[int]]) -> Tuple[int, List[List[int]]]:
    """Exact Gauss-Jordan RREF over Q; returns (rank, integer nullspace basis vectors)."""
    if not matrix:
        return 0, []
    m = len(matrix)
    n = len(matrix[0])
    A = [[Fraction(v, 1) for v in row] for row in matrix]
    pivot_cols: List[int] = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                factor = A[i][c]
                A[i] = [A[i][j] - factor * A[r][j] for j in range(n)]
        pivot_cols.append(c)
        r += 1
        if r == m:
            break

    piv_set = set(pivot_cols)
    free_cols = [c for c in range(n) if c not in piv_set]
    basis: List[List[int]] = []
    for fc in free_cols:
        vec = [Fraction(0, 1)] * n
        vec[fc] = Fraction(1, 1)
        for row_idx, pc in enumerate(pivot_cols):
            vec[pc] = -A[row_idx][fc]
        denom = 1
        for x in vec:
            denom = math.lcm(denom, x.denominator)
        int_vec = [int(x * denom) for x in vec]
        g = 0
        for v in int_vec:
            g = math.gcd(g, abs(v))
        if g > 1:
            int_vec = [v // g for v in int_vec]
        basis.append(int_vec)
    return len(pivot_cols), basis


def dot(a: List[int], b: List[int]) -> int:
    return sum(x * y for x, y in zip(a, b))


def quad_moment(v: List[int]) -> int:
    return sum(x * x for x in v)


def analyze_even_n(n_val: int, obs_moduli: List[int]) -> Dict[str, object]:
    primes = [p for p in range(2, n_val) if is_prime(p)]
    complements = [n_val - p for p in primes]
    target = [1 if is_prime(c) else 0 for c in complements]
    rows = [[1 if c % d == 0 else 0 for c in complements] for d in obs_moduli]

    rank, null_basis = exact_rref_nullspace(rows)
    kernel_dim = len(null_basis)

    # Pick the sparsest target-splitting vector in ker(O)
    splitting = [v for v in null_basis if dot(target, v) != 0]
    splitting.sort(key=lambda v: (sum(1 for x in v if x != 0), sum(abs(x) for x in v)))

    witness: Optional[Dict[str, object]] = None
    if splitting:
        delta = splitting[0]
        # Construct non-negative distributions f, g >= 0 with f - g = delta
        f = [max(x, 0) for x in delta]
        g = [max(-x, 0) for x in delta]
        # If quadMoment(f) == quadMoment(g) (symmetric support), add a minimal uniform
        # or basis-aligned positive baseline (1 at index 0) to BOTH f and g:
        # O*(f + e) = O*(g + e) still holds, target difference unchanged, and quadMoment
        # shifts by 2*(f_i - g_i) = 2*delta_i != 0!
        if quad_moment(f) == quad_moment(g):
            nz = next(i for i, x in enumerate(delta) if x != 0)
            f[nz] += 1
            g[nz] += 1
        assert [dot(r, f) for r in rows] == [dot(r, g) for r in rows]
        assert dot(target, f) != dot(target, g)

        # Find smallest extra modulus d <= n_val not in obs_moduli that breaks delta
        breakers = []
        obs_set = set(obs_moduli)
        for d in range(2, n_val):
            if d in obs_set:
                continue
            r_extra = [1 if c % d == 0 else 0 for c in complements]
            val = dot(r_extra, delta)
            if val != 0:
                breakers.append((d, val))
                if len(breakers) >= 5:
                    break

        witness = {
            "delta": delta,
            "f": f,
            "g": g,
            "target_f": dot(target, f),
            "target_g": dot(target, g),
            "quad_f": quad_moment(f),
            "quad_g": quad_moment(g),
            "top_breakers": breakers,
        }

    return {
        "N": n_val,
        "num_candidates": len(primes),
        "primes": primes,
        "obs_moduli": obs_moduli,
        "rows": rows,
        "target": target,
        "rank": rank,
        "kernel_dim": kernel_dim,
        "num_target_splitting_basis": len(splitting),
        "witness": witness,
    }


def fmt_int(v: int) -> str:
    return f"({v})" if v < 0 else str(v)


def fmt_vec(vec: List[int]) -> str:
    return "[" + ", ".join(fmt_int(v) for v in vec) + "]"


def fmt_rows(rows: List[List[int]]) -> str:
    return "[\n      " + ",\n      ".join(fmt_vec(r) for r in rows) + "\n    ]"


def emit_lean_cert(res: Dict[str, object], out_path: Path) -> None:
    N = res["N"]
    obs_moduli = res["obs_moduli"]
    rows = res["rows"]
    target = res["target"]
    w = res["witness"]
    assert w is not None, f"No target-splitting aliasing witness found for N={N}"

    lean_src = f"""/-
  parity-tools/ObservabilityCerts.lean
  AUTO-GENERATED by tools/obs_ablation_finder.py
  Pure Lean 4.36.0 (zero external dependencies, zero sorry).

  Machine-discovered Arithmetic Observability & Moment-Kernel Collapse Certificate
  for even integer N = {N} (prime candidates |P| = {res["num_candidates"]}):
  - Linear divisibility observables: d ∈ {obs_moduli} (rank = {res["rank"]}, ker dim = {res["kernel_dim"]});
  - Discovered non-negative alias pair (f, g) with O(f) = O(g) yet ⟨target, f⟩ = {w["target_f"]} ≠ {w["target_g"]} = ⟨target, g⟩;
  - Proves unconditionally (`obs_unrecoverable_N{N}`) that NO decoder `R : List Int → Int`
    (linear or nonlinear) from `obsVec O ·` can recover the prime-complement count on (f, g);
  - Proves with ZERO axioms (`obs_moment_collapse_N{N}`) that lifting to the quadratic moment
    strictly separates the alias pair (`quadMoment f = {w["quad_f"]} ≠ {w["quad_g"]} = quadMoment g`).
-/

namespace ParityTools.ObservabilityCerts

def sumL {{α : Type}} (l : List α) (f : α → Int) : Int :=
  l.foldr (fun x acc => f x + acc) 0

def dot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dot as bs

def obsVec (O : List (List Int)) (f : List Int) : List Int :=
  O.map (fun r => dot r f)

def quadMoment (f : List Int) : Int :=
  sumL f (fun x => x * x)

/-- Information-theoretic unrecoverability from identical observation vectors. -/
theorem unrecoverable_of_obsVec_eq (O : List (List Int)) (target f g : List Int)
    (heq : obsVec O f = obsVec O g)
    (hdiff : dot target f ≠ dot target g) :
    ¬ ∃ R : List Int → Int, R (obsVec O f) = dot target f ∧ R (obsVec O g) = dot target g := by
  rintro ⟨R, hRf, hRg⟩
  rw [heq] at hRf
  exact hdiff (hRf.symm.trans hRg)

def obsModuli_N{N} : List (List Int) :=
  {fmt_rows(rows)}

def targetPrimeComp_N{N} : List Int :=
  {fmt_vec(target)}

def aliasF_N{N} : List Int :=
  {fmt_vec(w["f"])}

def aliasG_N{N} : List Int :=
  {fmt_vec(w["g"])}

/-- **Zero-Axiom Kernel-Verified Aliasing + Quadratic Moment Collapse Certificate (N = {N})**:
    - `obsVec obsModuli_N{N} aliasF_N{N} = obsVec obsModuli_N{N} aliasG_N{N}`
    - `dot targetPrimeComp_N{N} aliasF_N{N} ≠ dot targetPrimeComp_N{N} aliasG_N{N}`
    - `quadMoment aliasF_N{N} ≠ quadMoment aliasG_N{N}` (nonlinear moment breaks linear aliasing!) -/
theorem obs_moment_collapse_N{N} :
    obsVec obsModuli_N{N} aliasF_N{N} = obsVec obsModuli_N{N} aliasG_N{N} ∧
    dot targetPrimeComp_N{N} aliasF_N{N} ≠ dot targetPrimeComp_N{N} aliasG_N{N} ∧
    quadMoment aliasF_N{N} ≠ quadMoment aliasG_N{N} := by
  decide

/-- **Unconditional Information-Theoretic Unrecoverability Theorem (N = {N})**:
    NO decoder `R : List Int → Int` (linear OR nonlinear) acting solely on the
    divisibility observation vector `obsVec obsModuli_N{N} ·` can recover the
    prime-complement count on both `aliasF_N{N}` and `aliasG_N{N}`. -/
theorem obs_unrecoverable_N{N} :
    ¬ ∃ R : List Int → Int,
      R (obsVec obsModuli_N{N} aliasF_N{N}) = dot targetPrimeComp_N{N} aliasF_N{N} ∧
      R (obsVec obsModuli_N{N} aliasG_N{N}) = dot targetPrimeComp_N{N} aliasG_N{N} := by
  have h := obs_moment_collapse_N{N}
  exact unrecoverable_of_obsVec_eq obsModuli_N{N} targetPrimeComp_N{N} aliasF_N{N} aliasG_N{N} h.1 h.2.1

end ParityTools.ObservabilityCerts

#print axioms ParityTools.ObservabilityCerts.obs_moment_collapse_N{N}
#print axioms ParityTools.ObservabilityCerts.obs_unrecoverable_N{N}
"""
    out_path.write_text(lean_src, encoding="utf-8")


def main() -> int:
    default_tools = Path(__file__).resolve().parents[1]
    default_lean = Path(os.environ.get("LEAN_BIN", "lean"))
    parser = argparse.ArgumentParser(description="Arithmetic Observability Aliasing Finder & Lean 4 Cert Compiler.")
    parser.add_argument("--n", type=int, default=60, help="Even integer N (default: 60)")
    parser.add_argument(
        "--moduli",
        type=str,
        default="1,2,3,5,7,11,13",
        help="Comma-separated divisibility moduli (default: 1,2,3,5,7,11,13)",
    )
    parser.add_argument(
        "--out-lean",
        type=Path,
        default=default_tools / "ObservabilityCerts.lean",
    )
    parser.add_argument(
        "--lean-bin",
        type=Path,
        default=default_lean,
    )
    parser.add_argument("--verify-lean", action="store_true")
    args = parser.parse_args()

    obs_moduli = [int(x.strip()) for x in args.moduli.split(",") if x.strip()]
    res = analyze_even_n(args.n, obs_moduli)

    print(f"=== Arithmetic Observability Analysis (N = {res['N']}) ===")
    print(f"  Prime candidates |P|     : {res['num_candidates']}")
    print(f"  Linear observables d     : {res['obs_moduli']}")
    print(f"  Observation rank / ker   : rank = {res['rank']}, dim ker(O) = {res['kernel_dim']}")
    print(f"  Target-splitting basis   : {res['num_target_splitting_basis']}")
    w = res["witness"]
    if w is not None:
        print(f"  Witness <target, f> != g : {w['target_f']} != {w['target_g']}")
        print(f"  Quadratic moment collapse: quad(f) = {w['quad_f']} != {w['quad_g']} = quad(g)")
        print(f"  Smallest breaking moduli : {w['top_breakers']}")
        emit_lean_cert(res, args.out_lean)
        print(f"Emitted Lean 4 certificate -> {args.out_lean}")
        if args.verify_lean:
            print(f"Running Lean 4 kernel verification: {args.lean_bin} {args.out_lean}")
            proc = subprocess.run([str(args.lean_bin), str(args.out_lean)], capture_output=True, text=True)
            if proc.stdout:
                print(proc.stdout.rstrip())
            if proc.stderr:
                print(proc.stderr.rstrip(), file=sys.stderr)
            return proc.returncode
    else:
        print("  No target-splitting alias found (target lies in row-space of O).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
