"""
parity-tools/tools/cegis_obs_loop.py

GX-Genesis Loop A (Iterative CEGIS Observability Expansion) +
Loop C (Multi-Scale Scaling Law & Late-Onset Counterexample Hunter) +
Zero-Axiom Dual-Ledger Lean 4 Compiler.
Pure Python 3 standard library (exact `fractions.Fraction`, zero external dependencies).

What it does:
1. Starts from ALL squarefree divisibility observables O_sf(N) = {1 <= d < N : d squarefree}
   on prime candidates P(N) = {p < N : p prime} with complement c = N - p and target
   t(p) = 1_{N - p is prime}.
2. Runs multi-round iterative CEGIS expansion:
   - Extracts exact RREF nullspace ker(O_k) and counts target-splitting basis vectors.
   - Picks a sparsest target-splitting RREF basis vector delta and splits it into
     non-negative (f, g) with O_k*f = O_k*g yet <target, f> != <target, g>.
   - Prefers a single row recovering the target, then the cheapest row breaking delta.
   - Iterates until the target annihilates the remaining kernel, then computes the exact
     cleared-denominator recovery identity `D * target = sum y_i * r_i`.
3. Samples 32, 40, 56, 60, 100, 146 and searches even N in [10, 120]:
   - Compare squarefree aliasing kernels and expansion rounds.
   - Find the first even N where all squarefree and prime-square rows miss the target.
4. Emits Lean certificates for the mixed aliases, their repair, and exact N=60 recovery.
"""

from __future__ import annotations

import argparse
import math
import os
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
from typing import Dict, Iterator, List, Optional, Tuple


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


def is_squarefree(n: int) -> bool:
    if n <= 0:
        return False
    d = 2
    while d * d <= n:
        if n % (d * d) == 0:
            return False
        d += 1
    return True


def radical(n: int) -> int:
    if n <= 1:
        return n
    r = 1
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            r *= d
            while x % d == 0:
                x //= d
        d += 1
    if x > 1:
        r *= x
    return r


def prime_power_cost(d: int) -> Tuple[int, int]:
    """Rank candidate moduli by structural simplicity: p^2 < p^3 < p^e < general composite."""
    x = d
    p = 2
    factors = []
    while p * p <= x:
        if x % p == 0:
            e = 0
            while x % p == 0:
                x //= p
                e += 1
            factors.append((p, e))
        p += 1
    if x > 1:
        factors.append((x, 1))
    if len(factors) == 1:
        base, exp = factors[0]
        return (exp, base)  # p^2 has cost (2, p), p^3 has (3, p)
    return (10 + len(factors), d)


def exact_rref_nullspace(matrix: List[List[int]]) -> Tuple[int, List[List[int]]]:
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
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(n)]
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


def solve_row_combination(rows: List[List[int]], target: List[int]) -> Optional[Tuple[List[int], int]]:
    """Solve sum_i y_i * rows[i] = target over Q; return cleared-denominator (int_y, scale)."""
    m = len(rows)
    n = len(target)
    # Solve A^T y = target, where A^T is n x m
    M = [[Fraction(rows[i][j], 1) for i in range(m)] + [Fraction(target[j], 1)] for j in range(n)]
    piv_cols: List[int] = []
    r = 0
    for c in range(m):
        piv = None
        for i in range(r, n):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(n):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [M[i][j] - fac * M[r][j] for j in range(m + 1)]
        piv_cols.append(c)
        r += 1
        if r == n:
            break

    # Check consistency
    for i in range(r, n):
        if M[i][m] != 0:
            return None

    y = [Fraction(0, 1)] * m
    for row_idx, pc in enumerate(piv_cols):
        y[pc] = M[row_idx][m]

    denom = 1
    for x in y:
        denom = math.lcm(denom, x.denominator)
    int_y = [int(x * denom) for x in y]
    return int_y, denom


def dot(a: List[int], b: List[int]) -> int:
    return sum(x * y for x, y in zip(a, b))


def build_div_row(complements: List[int], d: int) -> List[int]:
    return [1 if c % d == 0 else 0 for c in complements]


def run_cegis_loop_for_n(n_val: int, include_all_squarefree: bool = True) -> Dict[str, object]:
    primes = [p for p in range(2, n_val) if is_prime(p)]
    complements = [n_val - p for p in primes]
    target = [1 if is_prime(c) else 0 for c in complements]

    if include_all_squarefree:
        # Keep only distinct non-zero squarefree rows (deduplicated for speed)
        seen_rows = set()
        obs_moduli: List[int] = []
        rows: List[List[int]] = []
        for d in range(1, n_val):
            if not is_squarefree(d):
                continue
            row = build_div_row(complements, d)
            if any(row):
                key = tuple(row)
                if key not in seen_rows:
                    seen_rows.add(key)
                    obs_moduli.append(d)
                    rows.append(row)
    else:
        obs_moduli = [1] + [p for p in range(2, n_val) if is_prime(p)]
        rows = [build_div_row(complements, d) for d in obs_moduli]

    rounds: List[Dict[str, object]] = []
    added_moduli: List[int] = []
    obs_set = set(obs_moduli)

    # Use structural cost to break ties between candidates with the same effect.
    cand_moduli = sorted(
        [d for d in range(2, n_val) if d not in obs_set],
        key=prime_power_cost,
    )

    while True:
        rank, null_basis = exact_rref_nullspace(rows)
        splitting = [v for v in null_basis if dot(target, v) != 0]
        splitting.sort(key=lambda v: (sum(1 for x in v if x != 0), sum(abs(x) for x in v)))

        if not splitting:
            sol = solve_row_combination(rows, target)
            rounds.append(
                {
                    "round": len(rounds),
                    "rank": rank,
                    "ker_dim": len(null_basis),
                    "splitting_dim": 0,
                    "status": "closed_exact_recovery",
                    "recovery_scale": sol[1] if sol else None,
                }
            )
            return {
                "N": n_val,
                "num_candidates": len(primes),
                "initial_sf_count": len(obs_moduli) - len(added_moduli),
                "added_moduli": added_moduli,
                "final_moduli": obs_moduli,
                "final_rows": rows,
                "target": target,
                "rounds": rounds,
                "recovery": sol,
            }

        delta = splitting[0]
        f = [max(x, 0) for x in delta]
        g = [max(-x, 0) for x in delta]

        # On ker(A), one new row suffices iff it is a nonzero multiple of the
        # target there. Use delta as pivot and compare by cross multiplication.
        target_gap = dot(target, delta)
        chosen: Optional[int] = None
        for d in cand_moduli:
            if d in obs_set:
                continue
            row = build_div_row(complements, d)
            gap = dot(row, delta)
            if not gap:
                continue
            if chosen is None:
                chosen = d
            if all(target_gap * dot(row, v) == gap * dot(target, v) for v in null_basis):
                chosen = d
                break

        rounds.append(
            {
                "round": len(rounds),
                "rank": rank,
                "ker_dim": len(null_basis),
                "splitting_dim": len(splitting),
                "status": "aliased",
                "f": f,
                "g": g,
                "target_f": dot(target, f),
                "target_g": dot(target, g),
                "injected_modulus": chosen,
            }
        )
        if chosen is None:
            return {
                "N": n_val,
                "num_candidates": len(primes),
                "initial_sf_count": len(obs_moduli) - len(added_moduli),
                "added_moduli": added_moduli,
                "final_moduli": obs_moduli,
                "final_rows": rows,
                "target": target,
                "rounds": rounds,
                "recovery": None,
            }
        obs_set.add(chosen)
        obs_moduli.append(chosen)
        added_moduli.append(chosen)
        rows.append(build_div_row(complements, chosen))


def is_baseline_modulus(d: int) -> bool:
    root = math.isqrt(d)
    return is_squarefree(d) or (root * root == d and is_prime(root))


def p2_blind_cases(n_min: int, n_max: int) -> Iterator[Dict[str, object]]:
    """Even windows where the squarefree and prime-square rows miss the target."""
    for n_val in range(n_min + n_min % 2, n_max + 1, 2):
        primes = [p for p in range(2, n_val) if is_prime(p)]
        complements = [n_val - p for p in primes]
        target = [1 if is_prime(c) else 0 for c in complements]

        seen = set()
        moduli: List[int] = []
        rows: List[List[int]] = []
        for d in range(1, n_val):
            if not is_baseline_modulus(d):
                continue
            r = build_div_row(complements, d)
            if any(r):
                k = tuple(r)
                if k not in seen:
                    seen.add(k)
                    moduli.append(d)
                    rows.append(r)

        _, null_basis = exact_rref_nullspace(rows)
        splitting = [v for v in null_basis if dot(target, v) != 0]
        if splitting:
            splitting.sort(key=lambda v: (sum(1 for x in v if x != 0), sum(abs(x) for x in v)))
            delta = splitting[0]
            f = [max(x, 0) for x in delta]
            g = [max(-x, 0) for x in delta]
            breakers = [d for d in range(2, n_val) if dot(build_div_row(complements, d), delta)]
            yield {
                "kernel": null_basis,
                "N": n_val,
                "primes": primes,
                "complements": complements,
                "moduli": moduli,
                "rows": rows,
                "target": target,
                "f": f,
                "g": g,
                "target_f": dot(target, f),
                "target_g": dot(target, g),
                "breaker": breakers[0] if breakers else None,
                "breakers": breakers,
            }


def hunt_first_p2_blind_n(n_max: int = 200) -> Optional[Dict[str, object]]:
    return next(p2_blind_cases(10, n_max), None)


def scan_moments(n_min: int, n_max: int) -> None:
    """Count failures of exact recovery, testing added rows only on the old kernel."""
    tau = [0] * n_max
    for d in range(1, n_max):
        for x in range(d, n_max, d):
            tau[x] += 1
    failures = {name: [] for name in ("baseline", "M1", "M2", "M1+M2", "M1+M2+M3")}
    for case in p2_blind_cases(n_min, n_max):
        failures["baseline"].append(case["N"])
        counts = [tau[x] for x in case["complements"]]
        t = [dot(case["target"], v) for v in case["kernel"]]
        powers = (counts, [x * x for x in counts], [x ** 3 for x in counts])
        moments = [[dot(row, v) for v in case["kernel"]] for row in powers]
        for name, added in (("M1", moments[:1]), ("M2", moments[1:2]),
                            ("M1+M2", moments[:2]), ("M1+M2+M3", moments)):
            if solve_row_combination(added, t) is None:
                failures[name].append(case["N"])
    print(f"Even N in [{n_min}, {n_max}]")
    for name, ns in failures.items():
        print(f"  {name}: {len(ns)} failures, first = {ns[0] if ns else None}")


def check_n56(case: Dict[str, object]) -> None:
    """Check the entire baseline kernel, independently of the RREF basis order."""
    xs, rows, target = case["complements"], case["rows"], case["target"]
    rank, _ = exact_rref_nullspace(rows)
    assert (len(xs), rank) == (16, 14)
    u = [int(x == 9) - int(x == 27) for x in xs]
    v = [int(x in (45, 3)) - int(x in (15, 9)) for x in xs]
    assert all(dot(row, u) == dot(row, v) == 0 for row in rows)
    assert (dot(target, u), dot(target, v)) == (0, 1)
    div_rows = [build_div_row(xs, d) for d in range(1, 56)]
    assert [d for d, row in enumerate(div_rows, 1) if dot(row, v)] == [45]
    tau = list(map(sum, zip(*div_rows)))
    tau2 = [a * a for a in tau]
    for row, response in ((tau, (-1, 1)), (tau2, (-7, 15)),
                          (div_rows[26], (-1, 0)), (div_rows[44], (0, 1))):
        assert (dot(row, u), dot(row, v)) == response
        assert (solve_row_combination(rows + [row], target) is not None) == (response == (0, 1))
    assert solve_row_combination(rows + [tau, tau2], target) is not None
    print("  N=56: rank 14/16. Only d=45 suffices alone. Joint moments M1,M2 suffice.")


def check_single_repairs() -> None:
    """An indispensable row and a sufficient one-row repair are different tests."""
    for n, expected in ((56, [45]), (74, [27]), (110, [63]), (140, [])):
        case = next(p2_blind_cases(n, n))
        basis = case["kernel"]
        t = [dot(case["target"], v) for v in basis]
        repairs = []
        for d in range(1, n):
            row = build_div_row(case["complements"], d)
            if solve_row_combination([[dot(row, v) for v in basis]], t) is not None:
                repairs.append(d)
        assert repairs == expected, (n, repairs)


def check_seven_moment_alias() -> None:
    """Verify a sparse witness directly. Rows above max(xs) vanish on both inputs."""
    n = 8_156_260
    xs = [3 ** j for j in range(1, 10)] + [3 * 181, 9 * 181]
    delta = [(-1) ** i * math.comb(8, i) + int(i == 2) - int(i == 4) for i in range(9)] + [-1, 1]
    assert all(is_prime(n - x) for x in xs)
    assert [w for x, w in zip(xs, delta) if is_prime(x)] == [1]
    tau = [0] * len(xs)
    for d in range(1, max(xs) + 1):
        row = build_div_row(xs, d)
        tau = [a + b for a, b in zip(tau, row)]
        if dot(row, delta):
            assert not is_baseline_modulus(d)
    assert [dot([t ** k for t in tau], delta) for k in range(9)] == [0] * 8 + [40320]
    print("  N=8156260: baseline and M1 through M7 agree, targets 1 and 0, M8 gap 40320.")


def check_binary_windows() -> None:
    """Compare actual sets on every nonzero divisibility row and on raw tau moments."""
    for n, k, bs, signs in (
        (55_340, 1, [89, 113, 169, 187], [1, -1, -1, 1]),
        (6_561_100, 2, [323], [1, -1, -1, 0, 1, 1, -1]),
    ):
        pos = {3 ** (i + 1) for i, s in enumerate(signs) if s == 1}
        neg = {3 ** (i + 1) for i, s in enumerate(signs) if s == -1}
        g = neg | {b * x for b in bs for x in pos}
        alternatives = [(g - neg - {b * x for x in pos}) | pos | {b * x for x in neg} for b in bs]
        xs = sorted(g.union(*alternatives))
        assert len(xs) == (len(bs) + 1) * (len(pos) + len(neg))
        assert all(is_prime(n - x) for x in xs) and not any(map(is_prime, g))

        # Outside the union of these divisor sets every input gives zero.
        divisors = {x: {a for d in range(1, math.isqrt(x) + 1) if x % d == 0
                        for a in (d, x // d)} for x in xs}
        tau = [len(divisors[x]) for x in xs]
        rows = {d: build_div_row(xs, d) for d in set().union(*divisors.values())}
        seen = set()
        for b, f in zip(bs, alternatives):
            assert len(f) == len(g) and sum(map(is_prime, f)) == 1
            delta = [int(x in f) - int(x in g) for x in xs]
            assert all(dot(delta, [t ** j for t in tau]) == 0 for j in range(k + 1))
            assert dot(delta, [t ** (k + 1) for t in tau]) != 0
            separating = {d for d, row in rows.items() if dot(row, delta)}
            assert 9 * b in separating and not (separating & seen)
            assert all(d % 9 == 0 and not is_prime(radical(d)) for d in separating)
            seen.update(separating)
        print(f"  N={n}: {len(g)} points per input, moments through order {k}, "
              f"disjoint separator sets = {len(bs)}.")


def fmt_int(v: int) -> str:
    return f"({v})" if v < 0 else str(v)


def fmt_vec(vec: List[int]) -> str:
    return "[" + ", ".join(fmt_int(v) for v in vec) + "]"


def fmt_rows(rows: List[List[int]]) -> str:
    return "[\n      " + ",\n      ".join(fmt_vec(r) for r in rows) + "\n    ]"


def emit_dual_ledger_lean(p2_blind: Dict[str, object], cegis_res: Dict[str, object], out_path: Path) -> None:
    N_tomb = p2_blind["N"]
    N_pos = cegis_res["N"]
    y_star, scale = cegis_res["recovery"]
    # Compress final_rows to only those with non-zero y_star weight for fast kernel decide!
    nz_indices = [i for i, c in enumerate(y_star) if c != 0]
    pos_moduli = [cegis_res["final_moduli"][i] for i in nz_indices]
    pos_coeffs = [y_star[i] for i in nz_indices]
    pos_rows = [cegis_res["final_rows"][i] for i in nz_indices]

    lean_src = f"""/-
  parity-tools/CegisObsChainCerts.lean
  AUTO-GENERATED by tools/cegis_obs_loop.py (GX-Genesis Loop A + Loop C Dual Ledger).
  Pure Lean 4.36.0 (zero external dependencies, zero sorry, ZERO AXIOMS).

  Dual-Ledger Kernel Certificates:
  1. **Tombstone Certificate (Loop C Late-Onset Counterexample, N = {N_tomb})**:
     Python builds the distinct nonzero rows for squarefree moduli and prime squares
     below {N_tomb} (representatives {p2_blind["moduli"]}). For this pair, the separating
     moduli in [2, {N_tomb}) are {p2_blind["breakers"]}, with minimum {p2_blind["breaker"]}.
     Given these rows, Lean proves that no decoder can return both target values
     {p2_blind["target_f"]} and {p2_blind["target_g"]} from the identical observations.
     Lean also checks the N = 56 inputs, mixed-moment failures, and two recovery identities.
  2. **Exact CEGIS Recovery (Loop A, N = {N_pos})**:
     After CEGIS injects the non-squarefree moduli {cegis_res["added_moduli"]},
     `cegis_exact_recovery_N{N_pos}` proves with ZERO axioms the exact cleared-denominator
     linear recovery identity `linComb yStar activeRows = vecScale {scale} target`
     using active moduli {pos_moduli}. This identity gives no positivity estimate.
-/

namespace ParityTools.CegisObsChain

def dot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dot as bs

def vecAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: vecAdd xs ys

def vecScale (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: vecScale c xs

def linComb : List Int → List (List Int) → List Int
  | [], _ => []
  | _, [] => []
  | c :: cs, r :: rs => vecAdd (vecScale c r) (linComb cs rs)

def obsVec (O : List (List Int)) (f : List Int) : List Int :=
  O.map (fun r => dot r f)

theorem unrecoverable_of_obsVec_eq (O : List (List Int)) (target f g : List Int)
    (heq : obsVec O f = obsVec O g)
    (hdiff : dot target f ≠ dot target g) :
    ¬ ∃ R : List Int → Int, R (obsVec O f) = dot target f ∧ R (obsVec O g) = dot target g := by
  rintro ⟨R, hRf, hRg⟩
  rw [heq] at hRf
  exact hdiff (hRf.symm.trans hRg)

/-! ### 1. Loop C Tombstone Certificate: First Even N Where O_sf ∪ O_{{p²}} Fails (N = {N_tomb}) -/

def obsSfAndP2_N{N_tomb} : List (List Int) :=
  {fmt_rows(p2_blind["rows"])}

def target_N{N_tomb} : List Int :=
  {fmt_vec(p2_blind["target"])}

def aliasF_N{N_tomb} : List Int :=
  {fmt_vec(p2_blind["f"])}

def aliasG_N{N_tomb} : List Int :=
  {fmt_vec(p2_blind["g"])}

/-- **Zero-Axiom Tombstone Certificate (N = {N_tomb})**:
    The supplied rows cannot separate `aliasF_N{N_tomb}`
    from `aliasG_N{N_tomb}`, so NO decoder (linear or nonlinear) can recover `target_N{N_tomb}`! -/
theorem p2_blind_unrecoverable_N{N_tomb} :
    ¬ ∃ R : List Int → Int,
      R (obsVec obsSfAndP2_N{N_tomb} aliasF_N{N_tomb}) = dot target_N{N_tomb} aliasF_N{N_tomb} ∧
      R (obsVec obsSfAndP2_N{N_tomb} aliasG_N{N_tomb}) = dot target_N{N_tomb} aliasG_N{N_tomb} := by
  have heq : obsVec obsSfAndP2_N{N_tomb} aliasF_N{N_tomb} = obsVec obsSfAndP2_N{N_tomb} aliasG_N{N_tomb} := by
    decide
  have hdiff : dot target_N{N_tomb} aliasF_N{N_tomb} ≠ dot target_N{N_tomb} aliasG_N{N_tomb} := by
    decide
  exact unrecoverable_of_obsVec_eq obsSfAndP2_N{N_tomb} target_N{N_tomb} aliasF_N{N_tomb} aliasG_N{N_tomb} heq hdiff

/-! ### 1a. Distinguishing a pair vs. recovering a target on mixtures -/

def complements56 : List Nat := {p2_blind["complements"]}

def divRow (xs : List Nat) (d : Nat) : List Int :=
  xs.map fun x => if x % d = 0 then 1 else 0

def divisorCount (x : Nat) : Nat :=
  (((List.range x).map Nat.succ).filter fun d => x % d == 0).length

def tau56 : List Int := complements56.map fun x => (divisorCount x : Int)
def tauSq56 : List Int := tau56.map fun t => t * t

/-- Check the domain, primality flags and supplied representatives against divisibility. -/
theorem inputs_N56 :
    complements56 = ((List.range 56).filter fun p => divisorCount p == 2).map (56 - ·) ∧
    target_N56 = tau56.map (fun t => if t = 2 then 1 else 0) ∧
    obsSfAndP2_N56 = ({p2_blind["moduli"]} : List Nat).map (divRow complements56) := by
  decide

def aliasH_N56 : List Int := complements56.map fun x => if x = 9 ∨ x = 15 then 1 else 0

def separating (n : Nat) (xs : List Nat) (f g : List Int) : List Nat :=
  ((List.range (n - 1)).map Nat.succ).filter fun d =>
    let row := divRow xs d
    decide (dot row f ≠ dot row g)

/-- M1 misses F vs G. Among all 1 ≤ d < 56, only 45 separates F vs H. -/
theorem mixed_aliases_N56 :
    dot tau56 aliasF_N56 = dot tau56 aliasG_N56 ∧
    obsVec obsSfAndP2_N56 aliasF_N56 = obsVec obsSfAndP2_N56 aliasH_N56 ∧
    dot target_N56 aliasF_N56 = 1 ∧ dot target_N56 aliasH_N56 = 0 ∧
    separating 56 complements56 aliasF_N56 aliasG_N56 = [27, 45] ∧
    separating 56 complements56 aliasF_N56 aliasH_N56 = [45] := by
  decide

/-- M2 alone also fails on nonnegative integer weights. -/
theorem second_moment_alias_N56 :
    let f : List Int := complements56.map fun x => if x = 9 then 8 else if x = 45 ∨ x = 3 then 7 else 0
    let g : List Int := complements56.map fun x => if x = 27 then 15 else if x = 15 then 7 else 0
    obsVec (tauSq56 :: obsSfAndP2_N56) f = obsVec (tauSq56 :: obsSfAndP2_N56) g ∧
    separating 56 complements56 f g = [27, 45] ∧ dot target_N56 f = 7 ∧ dot target_N56 g = 0 := by
  decide

/-- Two exact identities. Neither implies a positive lower bound. -/
theorem exact_repairs_N56 :
    linComb [1, -1, -1, -1, -1, -1, -1, 1]
      ([1, 5, 7, 9, 11, 17, 39, 45].map (divRow complements56)) = target_N56 ∧
    linComb [1, -7, 18, -20, -6, -6, -6, -6, -6, -6]
      (tauSq56 :: tau56 :: [1, 2, 5, 7, 9, 11, 17, 39].map (divRow complements56)) = vecScale 8 target_N56 := by
  decide

/-- The joint repair fails at N = 110 even with the third moment.
    The six listed coordinates are the union of the supports. -/
theorem three_moment_alias_N110 :
    let xs : List Nat := [3, 9, 21, 27, 63, 81]
    let f : List Int := [1, 0, 0, 7, 1, 0]
    let g : List Int := [0, 4, 1, 0, 0, 4]
    let counts := xs.map fun x => (divisorCount x : Int)
    let target := counts.map fun t => if t = 2 then (1 : Int) else 0
    let moments := [counts, counts.map (fun t => t*t), counts.map (fun t => t*t*t)]
    (xs.map (fun x => divisorCount (110 - x))) = [2, 2, 2, 2, 2, 2] ∧
    separating 110 xs f g = [27, 63, 81] ∧
    obsVec moments f = [36, 152, 672] ∧ obsVec moments g = [36, 152, 672] ∧
    dot target f = 1 ∧ dot target g = 0 := by
  decide

/-! ### 2. Loop A Exact CEGIS Recovery After Injecting {cegis_res["added_moduli"]} (N = {N_pos}) -/

def cegisActiveRows_N{N_pos} : List (List Int) :=
  {fmt_rows(pos_rows)}

def cegisCoeffs_N{N_pos} : List Int :=
  {fmt_vec(pos_coeffs)}

def cegisTarget_N{N_pos} : List Int :=
  {fmt_vec(cegis_res["target"])}

/-- **Zero-Axiom CEGIS Recovery Certificate (N = {N_pos})**:
    After injecting the CEGIS-discovered moduli {cegis_res["added_moduli"]},
    the exact cleared-denominator linear combination recovers `{scale} * target` identically! -/
theorem cegis_exact_recovery_N{N_pos} :
    linComb cegisCoeffs_N{N_pos} cegisActiveRows_N{N_pos} = vecScale {scale} cegisTarget_N{N_pos} := by
  decide

end ParityTools.CegisObsChain

#print axioms ParityTools.CegisObsChain.p2_blind_unrecoverable_N{N_tomb}
#print axioms ParityTools.CegisObsChain.inputs_N56
#print axioms ParityTools.CegisObsChain.mixed_aliases_N56
#print axioms ParityTools.CegisObsChain.second_moment_alias_N56
#print axioms ParityTools.CegisObsChain.exact_repairs_N56
#print axioms ParityTools.CegisObsChain.three_moment_alias_N110
#print axioms ParityTools.CegisObsChain.cegis_exact_recovery_N{N_pos}
"""
    out_path.write_text(lean_src, encoding="utf-8")


def main() -> int:
    default_tools = Path(__file__).resolve().parents[1]
    default_lean = Path(os.environ.get("LEAN_BIN", "lean"))
    parser = argparse.ArgumentParser(description="GX-Genesis Loop A + Loop C CEGIS Observability Engine.")
    parser.add_argument(
        "--out-lean",
        type=Path,
        default=default_tools / "CegisObsChainCerts.lean",
    )
    parser.add_argument(
        "--lean-bin",
        type=Path,
        default=default_lean,
    )
    parser.add_argument("--verify-lean", action="store_true")
    parser.add_argument("--scan-moments", action="store_true",
                        help="Test divisor-count moments on even N through 1000, without emitting Lean.")
    args = parser.parse_args()
    check_seven_moment_alias()
    check_binary_windows()
    if args.scan_moments:
        scan_moments(10, 120)
        scan_moments(122, 1000)
        return 0

    print("=== Loop C: Squarefree baseline and CEGIS expansion ===")
    cegis_n60 = None
    for n_val in (32, 40, 56, 60, 100, 146):
        res = run_cegis_loop_for_n(n_val, include_all_squarefree=True)
        if n_val == 56:
            assert res["added_moduli"] == [9, 45]
        if n_val == 60:
            cegis_n60 = res
        init_split = res["rounds"][0]["splitting_dim"]
        n_rounds = len(res["added_moduli"])
        print(
            f"  N={n_val:3d} | |P|={res['num_candidates']:2d} | init_sf_rows={res['initial_sf_count']:2d} | "
            f"initial_splitting_basis_count={init_split} | CEGIS_injected={res['added_moduli']} ({n_rounds} rounds)"
        )

    print("\n=== Loop C: Searching even N in [10, 120] where O_sf U O_{p^2} STILL Fails ===")
    p2_blind = hunt_first_p2_blind_n(n_max=120)
    assert p2_blind is not None, "Expected a p^2-blind even N <= 120"
    assert (p2_blind["N"], p2_blind["breakers"]) == (56, [27, 45])
    check_n56(p2_blind)
    check_single_repairs()
    print(
        f"  First p^2-blind N in [10, 120] = {p2_blind['N']} "
        f"(|O_sf U O_{{p^2}}| = {len(p2_blind['moduli'])}, "
        f"<t,f>={p2_blind['target_f']} != <t,g>={p2_blind['target_g']}, "
        f"separating moduli below N = {p2_blind['breakers']})"
    )

    assert cegis_n60 is not None
    emit_dual_ledger_lean(p2_blind, cegis_n60, args.out_lean)
    print(f"\nEmitted Dual-Ledger Lean 4 certificate -> {args.out_lean}")

    if args.verify_lean:
        print(f"Running Lean 4 kernel verification: {args.lean_bin} {args.out_lean}")
        proc = subprocess.run([str(args.lean_bin), str(args.out_lean)], capture_output=True, text=True)
        if proc.stdout:
            print(proc.stdout.rstrip())
        if proc.stderr:
            print(proc.stderr.rstrip(), file=sys.stderr)
        return proc.returncode
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
