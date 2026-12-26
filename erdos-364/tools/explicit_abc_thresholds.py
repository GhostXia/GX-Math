#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
explicit_abc_thresholds.py
==========================
Task 4A: exact explicit-abc / Baker (2004) numeric calibration for Erdos #364.

All *integer* thresholds below are computed with exact Python big integers.
The only real-logarithm computations are in the Baker section, where the
natural logarithms are evaluated with `decimal` at 60 significant digits and
all crossing points are bracketed by bisection (the final bracket widths are
far below 1e-20; see the printed margins).  No floating-point number is used
for any integer inequality.

Normalisation
-------------
`ExplicitAbcAt p q K` (p, q, K positive naturals, reduced or not):

    for all coprime positive a, b with c := a + b,
        c^q <= K^q * rad(a*b*c)^(q+p).

Writing eps = p/q this is exactly  c <= K * rad(abc)^(1+eps).
For p = 1 and q = n+1 it is Alpoge's `AlpogeAbcInequalityAt n`:
    c^(n+1) <= (alpogeK n)^(n+1) * rad(a*b*c)^(n+2).

The hypothesis is monotone in K: if it holds for K it holds for every K' >= K.
Throughout, "threshold" K_max means the *largest* integer K for which the
derived bound still forces the target; any K <= K_max gives that cutoff, and K = K_max+1
admits a boundary value that the bare inequality no longer excludes.

Run
---
    python erdos-364/tools/explicit_abc_thresholds.py

Optional:
    python erdos-364/tools/explicit_abc_thresholds.py --json OUT.json
"""

from __future__ import annotations

import json
import math
import re
import sys
from decimal import Decimal, getcontext
from math import gcd, isqrt
from pathlib import Path

getcontext().prec = 60
D = Decimal
LN10 = D(10).ln()

REPO = Path(__file__).resolve().parents[2]  # .../GX-Math
LEAN_PURE = REPO / "erdos-364" / "lean" / "pure"


# ---------------------------------------------------------------------------
# 0. Basic exact integer / arithmetic helpers
# ---------------------------------------------------------------------------

def iroot(n: int, k: int) -> int:
    """Exact floor of the k-th root of n >= 0."""
    if n < 2:
        return n
    lo, hi = 1, 1 << ((n.bit_length() + k - 1) // k + 1)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** k <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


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
    d = 2
    while d * d <= n:
        if n % (d * d) == 0:
            return False
        d += 1
    return True


def allowed_pair(a: int, b: int) -> bool:
    """Forced-residue admissible coprime squarefree pair (a,b):
    (a,b) == (3,5) or (7,1) mod 8."""
    if a <= 0 or b <= 0 or a % 2 == 0 or b % 2 == 0:
        return False
    if gcd(a, b) != 1:
        return False
    if not (is_squarefree(a) and is_squarefree(b)):
        return False
    return (a % 8 == 3 and b % 8 == 5) or (a % 8 == 7 and b % 8 == 1)


def F(a: int, b: int, p: int, q: int) -> int:
    """Lower bound for (ab)^(q+p) * X^(q-3p) using X = a^3 s^2 + 1 >= a^3 + 1."""
    d = q - 3 * p
    if d < 0:
        raise ValueError("F is only used for q >= 3p")
    return (a * b) ** (q + p) * (a ** 3 + 1) ** d


# ---------------------------------------------------------------------------
# 1. Triple cutoff: X^(q-3p) < K^(2q)  (X = x+1 for a powerful triple)
# ---------------------------------------------------------------------------

def kmax_triple(B: int, p: int, q: int):
    """Largest integer K with K^(2q) <= (B+1)^(q-3p); None if q <= 3p."""
    d = q - 3 * p
    if d <= 0:
        return None
    return iroot((B + 1) ** d, 2 * q)


def x_cutoff(K: int, p: int, q: int):
    """Largest X with X^(q-3p) < K^(2q); None if q <= 3p."""
    d = q - 3 * p
    if d <= 0:
        return None
    return iroot(K ** (2 * q) - 1, d)


def section_triple() -> dict:
    print("=" * 78)
    print("1. TRIPLE CUTOFF  (strong triple x,x+1,x+2 powerful, X=x+1)")
    print("   Derived exactly: X^(q-3p) < K^(2q).")
    print("   Cutoff X <= B iff K^(2q) <= (B+1)^(q-3p).")
    print("=" * 78)
    out = {}
    for (p, q, name) in [(1, 3, "1/3"), (1, 4, "1/4"), (1, 5, "1/5")]:
        d = q - 3 * p
        out[f"eps_{name}"] = {"d": d}
        print(f"\neps = {name} (p={p}, q={q}, exponent d=q-3p={d})")
        if d == 0:
            print("   X^0 = 1 < K^6: for K >= 2 the bound is vacuous; K = 1 contradicts")
            print("   the existence of any triple.  No nontrivial cutoff from (T1).")
            out[f"eps_{name}"] = {"d": 0, "Kmax_1e14": None, "Kmax_1e13": None}
            continue
        for B, tag in [(10 ** 14, "1e14"), (10 ** 13, "1e13")]:
            Kmax = kmax_triple(B, p, q)
            Xmax = x_cutoff(Kmax, p, q)
            Xnext = x_cutoff(Kmax + 1, p, q)
            lhs = Kmax ** (2 * q)
            rhs = (B + 1) ** d
            lhs_next = (Kmax + 1) ** (2 * q)
            assert lhs <= rhs < lhs_next
            print(f"   B = 10^{len(str(B))-1}: K_max = {Kmax}")
            print(f"      exact: {Kmax}^{2*q} = {lhs:,} <= {B+1:,}^{d} = {rhs:,}")
            print(f"             {Kmax+1}^{2*q} = {lhs_next:,} > {rhs:,}")
            print(f"      cutoff at K_max: X <= {Xmax:,}")
            print(f"      K_max+1 = {Kmax+1} allows X = {Xnext:,}"
                  f" (e.g. X = 10^{len(str(B))-1}+1 is not excluded)")
            out[f"eps_{name}"][f"Kmax_{tag}"] = Kmax
            out[f"eps_{name}"][f"cutoff_{tag}"] = Xmax
    print("\nGeneral eps = p/q with q > 3p (eps < 1/3):")
    print("   K_max(B) = floor((B+1)^((q-3p)/(2q))) = floor((B+1)^((1-3eps)/2)),")
    print("   independent of the representation p/q.")
    print("For q = 3p (eps = 1/3) the triple exponent vanishes; use the CubePair bound.")
    print("For q < 3p (eps > 1/3) the same manipulation gives only a lower bound on X.")
    return out


# ---------------------------------------------------------------------------
# 2. CubePair discriminant thresholds
# ---------------------------------------------------------------------------

def kmax_disc_simple(p: int, q: int) -> int:
    """Largest K with K^(2q) <= 31^(q+p), i.e. ab < K^(2q/(q+p)) <= 31."""
    return iroot(31 ** (q + p), 2 * q)


def coupled_minF(p: int, q: int, entry030: bool = False):
    """Return (M, (a,b)): minimum of F(a,b) over admissible pairs with ab >= 31.
    For q=4,5 the minimum is at (3,13); the next one is (3,29).
    If entry030=True we skip (3,13), which Entry 030 (witness 3) kills for all s,t.
    """
    candidates = []
    # a <= 60 is enough for q=4,5; use exact monotonicity bounds and a safe loop.
    for a in range(3, 80):
        for b in range(1, 80):
            if a * b < 31 or not allowed_pair(a, b):
                continue
            candidates.append((F(a, b, p, q), a, b))
    candidates.sort()
    if not entry030:
        return candidates[0][0], candidates[0][1], candidates[0][2], candidates[1]
    # skip (3,13)
    for val, a, b in candidates:
        if (a, b) != (3, 13):
            return val, a, b, None
    raise RuntimeError("no candidate")


def section_disc() -> dict:
    print("\n" + "=" * 78)
    print("2. CUBEPAIR DISCRIMINANT  (b^3 t^2 = a^3 s^2 + 2, X = a^3 s^2 + 1)")
    print("   Derived exactly: (ab)^(q+p) * X^(q-3p) < K^(2q).")
    print("   At q = 3p: (ab)^4 < K^6  <=>  (ab)^2 < K^3.")
    print("=" * 78)
    out = {}

    for (p, q, name) in [(1, 3, "1/3"), (1, 4, "1/4"), (1, 5, "1/5")]:
        d = q - 3 * p
        print(f"\neps = {name}:  (ab)^{q+p} X^{d} < K^{2*q}")
        Ksimple = kmax_disc_simple(p, q)
        assert Ksimple ** (2 * q) <= 31 ** (q + p) < (Ksimple + 1) ** (2 * q)
        abmax = iroot(Ksimple ** (2 * q) - 1, q + p)
        print(f"   (a) ab-only bound (drop X >= 1): K_max = {Ksimple}")
        print(f"       K^{2*q} = {Ksimple**(2*q):,} <= 31^{q+p} = {31**(q+p):,}"
              f" < {(Ksimple+1)**(2*q):,}")
        print(f"       guarantees ab <= {abmax}, hence (ab)^2 <= {abmax*abmax} <= 900.")
        out[f"eps_{name}"] = {"Kmax_simple": Ksimple, "abmax_simple": abmax}
        if d == 0:
            print("       At q=3p the bound is exactly (ab)^2 < K^3.")
            print("       K=9: (ab)^2 < 729 => ab <= 26.  K=10: 31^2 = 961 < 1000,")
            print("       so the bare bound no longer excludes ab = 31 (only (31,1)).")
            out[f"eps_{name}"].update({"Kmax_coupled": 9, "abmax_coupled": 26,
                                       "Kmax_with030": 9})
            continue

        # coupled sharpening
        M, aa, bb, nxt = coupled_minF(p, q, entry030=False)
        Kc = iroot(M, 2 * q)
        assert Kc ** (2 * q) <= M < (Kc + 1) ** (2 * q)
        print(f"   (b) coupled bound using X >= a^3 + 1 and the forced residue classes:")
        print(f"       min over ab>=31 of (ab)^{q+p}(a^3+1)^{d} is at (a,b)=({aa},{bb}):")
        print(f"       F({aa},{bb}) = {M:,}")
        print(f"       {Kc}^{2*q} = {Kc**(2*q):,} <= F < {(Kc+1)**(2*q):,} = {(Kc+1)**(2*q):,}")
        print(f"       => K_max(coupled) = {Kc}; it forces ab <= 30, (ab)^2 <= 900.")
        if nxt is not None:
            val2, a2, b2 = nxt
            print(f"       next candidate: F({a2},{b2}) = {val2:,}")
        # with Entry 030
        M2, a2, b2, _ = coupled_minF(p, q, entry030=True)
        Kc30 = iroot(M2, 2 * q)
        assert Kc30 ** (2 * q) <= M2 < (Kc30 + 1) ** (2 * q)
        print(f"   (c) using Entry 030 to kill (3,13) for all s,t:")
        print(f"       min over remaining ab>=31 is F({a2},{b2}) = {M2:,}")
        print(f"       K_max(with Entry 030) = {Kc30}.")
        out[f"eps_{name}"].update({
            "Kmax_coupled": Kc, "abmax_coupled": 30,
            "Fmin": M, "Fmin_pair": [aa, bb],
            "Fnext": nxt[0], "Fnext_pair": [nxt[1], nxt[2]],
            "Kmax_with030": Kc30,
        })
    print("\nGeneral eps = p/q <= 1/3, simple ab-only:  K_max = floor(31^((1+eps)/2)).")
    print("Coupled sharpening uses the exact admissible pair minimum F.")
    return out


# ---------------------------------------------------------------------------
# 3. Residual finite search from (ab)^(q+p) * (a^3 s^2 + 1)^(q-3p) < K^(2q)
# ---------------------------------------------------------------------------

def s_max_for_pair(a: int, b: int, p: int, q: int, K: int) -> int:
    """Largest s >= 0 (0 = none) with the CubePair bound strictly satisfied."""
    d = q - 3 * p
    M = K ** (2 * q)
    ab = a * b
    fac = ab ** (q + p)
    if fac * (a ** 3 + 1) ** d >= M:
        return 0

    def ok(s: int) -> bool:
        return fac * (a ** 3 * s * s + 1) ** d < M

    lo, hi = 1, 1
    while ok(hi):
        hi *= 2
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if ok(mid):
            lo = mid
        else:
            hi = mid - 1
    return lo


def residual_pairs(p: int, q: int, K: int):
    """All admissible (a,b) with s_max >= 1.  Bounds: F >= a^(q+p+3d) = a^(4q-8p?)
    Use explicit monotone cutoffs: F(a,b) >= (a*b)^(q+p) * a^(3d), and
    F(a,b) >= (3b)^(q+p) * 28^d for a >= 3.
    """
    d = q - 3 * p
    M = K ** (2 * q)
    res = []
    # F >= a^(q+p) * a^(3d) = a^(4q-8p) = a^(4d) ... for b=1; since b>=1:
    # (ab)^(q+p)*(a^3+1)^d >= a^(q+p+3d).
    amax = 1
    while (amax + 1) ** (q + p + 3 * d) < M:
        amax += 1
    amax = min(amax, 500)
    # F >= (3b)^(q+p) * 28^d for a >= 3
    bmax = 1
    while (3 * (bmax + 1)) ** (q + p) * 28 ** d < M:
        bmax += 1
    bmax = min(bmax, 20000)
    for a in range(3, amax + 1):
        if a % 8 not in (3, 7):
            continue
        for b in range(1, bmax + 1):
            if not allowed_pair(a, b):
                continue
            sm = s_max_for_pair(a, b, p, q, K)
            if sm >= 1:
                res.append((a, b, a * b, sm))
    return sorted(res, key=lambda t: (t[2], t[0])), amax, bmax


def scan_endpoint_solutions(res):
    """For every residual pair scan s=1..s_max for b^3 t^2 = a^3 s^2 + 2."""
    sols = []
    for (a, b, ab, sm) in res:
        b3 = b ** 3
        a3 = a ** 3
        for s in range(1, sm + 1):
            num = a3 * s * s + 2
            if num % b3:
                continue
            t2 = num // b3
            t = isqrt(t2)
            if t * t == t2:
                X = a3 * s * s + 1
                sols.append((a, b, s, t, X))
    return sols


def factor_small(n: int, bound: int = 100000):
    """Partial trial factorisation for displaying the witness."""
    fac = []
    d = 2
    while d * d <= n and d <= bound:
        while n % d == 0:
            fac.append(d)
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fac.append(n)
    return fac


def section_finite() -> dict:
    print("\n" + "=" * 78)
    print("3. FINITE SEARCH CONSEQUENCES  (residual pairs with s_max >= 1)")
    print("   Bound: (ab)^(q+p) * (a^3 s^2 + 1)^(q-3p) < K^(2q).")
    print("=" * 78)
    cases = [
        (1, 4, 8, "eps=1/4, K<=8"),
        (1, 4, 9, "eps=1/4, K<=9"),
        (1, 4, 10, "eps=1/4, K<=10"),
        (1, 4, 14, "eps=1/4, K<=14"),
        (1, 4, 42, "eps=1/4, K<=42"),
        (1, 4, 56, "eps=1/4, K<=56"),
        (1, 5, 7, "eps=1/5, K<=7"),
        (1, 5, 17, "eps=1/5, K<=17"),
        (1, 5, 630, "eps=1/5, K<=630 (summary only)"),
    ]
    out = {}
    for (p, q, K, label) in cases:
        res, amax, bmax = residual_pairs(p, q, K)
        b1 = [r for r in res if r[1] == 1]
        nonb1 = [r for r in res if r[1] != 1]
        print(f"\n--- {label}:  {len(res)} residual pair(s): {len(b1)} with b=1, "
              f"{len(nonb1)} with b>=5")
        print(f"    (search ranges: a <= {amax}, b <= {bmax})")
        if len(res) <= 25:
            for r in res:
                print(f"      (a,b)=({r[0]},{r[1]}), ab={r[2]}, s <= {r[3]}")
            sols = scan_endpoint_solutions(res)
            if sols:
                for (a, b, s, t, X) in sols:
                    fac = factor_small(X)
                    w = next((f for f in fac if X % (f * f) != 0), None)
                    print(f"      endpoint solution found: (a,b,s,t)=({a},{b},{s},{t}),"
                          f" X={X:,}; partial factors {fac[:6]}"
                          f" -> non-powerful witness {w}")
            else:
                print("      no endpoint solution in the whole residual box"
                      " (hence no triple).")
            out[label] = {
                "pairs": len(res), "b1": len(b1), "nonb1": len(nonb1),
                "max_s": max(r[3] for r in res) if res else 0,
                "solutions": [(a, b, s, t, X) for (a, b, s, t, X) in sols],
            }
        else:
            max_s = max(r[3] for r in res)
            max_b1_s = max((r[3] for r in b1), default=0)
            print(f"      max s over all residual pairs = {max_s}; max s for b=1 = {max_b1_s}")
            print(f"      first non-b=1 pairs: {nonb1[:6]}")
            sols = scan_endpoint_solutions(res)
            print(f"      endpoint solutions in residual box: {len(sols)}")
            if sols:
                for (a, b, s, t, X) in sols[:10]:
                    fac = factor_small(X)
                    w = next((f for f in fac if X % (f * f) != 0), None)
                    print(f"        (a,b,s,t)=({a},{b},{s},{t}), X={X:,},"
                          f" witness={w}")
            out[label] = {
                "pairs": len(res), "b1": len(b1), "nonb1": len(nonb1),
                "max_s": max_s, "max_b1_s": max_b1_s,
                "num_solutions": len(sols),
            }
        # special note for the 1e13 triple cutoff
        if (p, q, K) == (1, 4, 42):
            Xmax = x_cutoff(42, 1, 4)
            sb = iroot((Xmax - 1) // 27, 2) if Xmax >= 28 else 0
            print(f"    generic triple cutoff X <= {Xmax:,}; for (a,b)=(3,5),"
                  f" s <= {sb:,}.")
    return out


# ---------------------------------------------------------------------------
# 4. Entry 022 and coverage analysis
# ---------------------------------------------------------------------------

def parse_lean_pairs(path: Path, name: str):
    """Parse a `def <name> : List (Nat × Nat ...) := [ ... ]` list of tuples."""
    text = path.read_text(encoding="utf-8")
    m = re.search(rf"def {re.escape(name)}\s*:[^=]*:=\s*\[(.*?)\]", text, re.S)
    if not m:
        return None
    body = m.group(1)
    out = []
    for tup in re.findall(r"\(([^()]*)\)", body):
        parts = [int(x.strip()) for x in tup.split(",") if x.strip().isdigit()]
        if parts:
            out.append(tuple(parts))
    return out


def section_coverage() -> dict:
    print("\n" + "=" * 78)
    print("4. ENTRY 022 / 1e13 AND UNCONDITIONAL COVERAGE BELOW (ab)^2 <= 900")
    print("=" * 78)
    out = {}

    # --- allowed pairs with ab <= 30 ---
    pairs30 = []
    for a in range(1, 31):
        for b in range(1, 31):
            if a * b <= 30 and allowed_pair(a, b):
                pairs30.append((a, b, a * b))
    print("Allowed coprime squarefree forced-residue pairs with ab <= 30:")
    print("   ", pairs30)
    out["allowed_pairs_ab_le_30"] = pairs30

    # --- explicit endpoint solutions ---
    sol35_first = (3, 5, 715893, 332717)
    a, b, s, t = sol35_first
    X35 = a ** 3 * s * s + 1
    assert b ** 3 * t * t == a ** 3 * s * s + 2 == 13837575261125
    assert X35 == 13837575261124
    fac35 = factor_small(X35)
    w35 = 19
    assert X35 % w35 == 0 and X35 % (w35 * w35) != 0
    print("\nGenuine endpoint solution for (a,b)=(3,5):")
    print(f"   (a,b,s,t) = (3,5,{s},{t})")
    print(f"   125*t^2 = {125*t*t:,} = 27*s^2 + 2 = {27*s*s+2:,}")
    print(f"   X = 27*s^2 + 1 = {X35:,}  (< 10^14: {X35 < 10**14};"
          f" < 10^13: {X35 < 10**13})")
    print(f"   X is even, 19 | X, 19^2 does not divide X  (X % 361 = {X35 % 361});"
          f" partial factors: {fac35[:8]}")
    print("   => X is NOT powerful; this is not a triple, but it IS genuine CubePairData.")
    out["solution_3_5_first"] = {"s": s, "t": t, "X": X35, "witness": w35}

    # second (3,5) solution from the Pell orbit (lead's data)
    s2 = 19812446532824403357
    t2 = 9207993056310455099
    assert 125 * t2 * t2 == 27 * s2 * s2 + 2
    X2 = 27 * s2 * s2 + 1
    print(f"   second Pell solution: (s,t)=({s2},{t2}), X={X2:,} (>>10^14)")
    out["solution_3_5_second"] = {"s": s2, "t": t2, "X": X2}

    # (7,1) known solution
    a, b, s, t = 7, 1, 617, 11427
    X71 = 7 ** 3 * s * s + 1
    assert t * t == 7 ** 3 * s * s + 2 == 130576329
    assert X71 == 130576328
    assert X71 % 29 == 0 and X71 % (29 * 29) != 0
    print("\nGenuine endpoint solution for (a,b)=(7,1) (Entry 013 known solution):")
    print(f"   (a,b,s,t)=({a},{b},{s},{t}), X={X71:,}, X = 2^3 * 29 * 197 * 2857")
    print("   witness 29 => middle NOT powerful.  It is not killed by Entry 040")
    print("   (Entry 040 is only (b,s)=(1,1)); Entry 041 kills s<=30 except {1,7,17,23},")
    print("   so s=617 is outside the certified kernel box.")
    out["solution_7_1_known"] = {"s": s, "t": t, "X": X71, "witness": 29}

    # --- Lean lists, if present ---
    killed = parse_lean_pairs(LEAN_PURE / "UnifiedGenusSieve.lean", "killedPairsLe1000")
    if killed is not None:
        killed_ab = {(x[0], x[1]) for x in killed if len(x) >= 2}
        print(f"\nParsed Entry 030 killedPairsLe1000: {len(killed)} triples.")
        for pr in [(15, 1), (3, 13), (3, 5), (7, 1), (23, 1), (31, 1), (3, 29)]:
            print(f"   Entry 030 contains {pr}: {pr in killed_ab}")
        out["entry030_contains"] = {str(pr): (pr in killed_ab)
                                    for pr in [(15, 1), (3, 13), (3, 5), (7, 1),
                                               (23, 1), (31, 1), (3, 29)]}
    rem = parse_lean_pairs(LEAN_PURE / "SmallKernelLocalSieve.lean", "remainingKernelsLe30")
    if rem is not None:
        remset = set(rem)
        print(f"\nParsed Entry 041 remainingKernelsLe30: {len(rem)} pairs.")
        for pr in [(1, 1), (1, 7), (1, 17), (1, 23), (5, 1), (5, 3), (5, 9),
                   (5, 13), (5, 27)]:
            print(f"   remaining for kernel (b,s)={pr}: {pr in remset}")
        out["entry041_remaining"] = {str(pr): (pr in remset)
                                     for pr in [(1, 1), (1, 7), (1, 17), (1, 23),
                                                (5, 1), (5, 3), (5, 9), (5, 13),
                                                (5, 27)]}
        # Which s<=30 with b=5 survive?
        surv5 = sorted(s for (b, s) in rem if b == 5)
        surv1 = sorted(s for (b, s) in rem if b == 1)
        print(f"   b=5 surviving s<=30: {surv5}")
        print(f"   b=1 surviving s<=30: {surv1}")
        out["surv5"] = surv5
        out["surv1"] = surv1

    # --- local obstruction scan (evidence only) ---
    def local_ok(a, b, m):
        a3 = a ** 3 % m
        b3 = b ** 3 % m
        inv = pow(b3, -1, m) if gcd(b3, m) == 1 else None
        sq = {t * t % m for t in range(m)}
        for s in range(m):
            rhs = (a3 * s * s + 2) % m
            if inv is not None:
                if (rhs * inv) % m in sq:
                    return True
            else:
                for t in range(m):
                    if (b3 * t * t - rhs) % m == 0:
                        return True
        return False

    print("\nLocal obstruction scan (smallest m with no residue solution; evidence only):")
    loc = {}
    for pr in [(3, 5), (7, 1), (15, 1), (23, 1), (31, 1), (3, 13), (3, 29), (7, 17), (11, 5)]:
        witness = None
        for m in range(2, 401):
            if not local_ok(pr[0], pr[1], m):
                witness = m
                break
        loc[str(pr)] = witness
        print(f"   (a,b)={pr}: {witness}")
    out["local_obstruction"] = loc

    # --- max coverage thresholds ---
    print("\nCoverage thresholds (honest):")
    print("   * Endpoint-level (CubePairData -> kill by 030/041/040/043), no X bound:")
    print("       fails for every C > 49 because (7,1,617,11427) is genuine, uncovered,")
    print("       and has (ab)^2 = 49.  For C <= 49 the statement is vacuous (no admissible")
    print("       pair has ab < 7).  So no nonvacuous C is covered by these entries alone.")
    print("   * With Entry 022 (b=1 triples, X <= 1e13) and X <= 1e13:")
    print("       (ab)^2 < 225 (ab <= 14) leaves only (7,1) with b=1 -> Entry 022 closes it.")
    print("       (ab)^2 <= 900 also leaves (3,5); it is covered only after checking")
    print("       no (3,5) endpoint solution with X <= 1e13 (s <= 608,580), or, at")
    print("       X <= 1e14, after checking the actual solution at X = 13,837,575,261,124")
    print("       (middle non-powerful, witness 19).  At X <= 1e14 and (ab)=(3,5),")
    print("       s <= 1,924,500; at X <= 1e14 and (ab)=(7,1), s <= 539,949.")
    print("   * Entry 040 only kills (b,s)=(1,1); it does NOT kill all b=1.")
    print("   * Entry 059 only kills (b,s)=(5,1); it does NOT kill (a,b)=(3,5) with s=715893.")
    return out


# ---------------------------------------------------------------------------
# 5. Baker (2004)
# ---------------------------------------------------------------------------

def keff(N_exp: int, w: int, alpha_num: int, alpha_den: int) -> Decimal:
    """(6/5) (ln N)^w / (w! N^alpha), N = 10^N_exp, alpha = alpha_num/alpha_den."""
    fac = math.factorial(w)
    lnN = D(N_exp) * LN10
    Na = D(10) ** (D(N_exp) * D(alpha_num) / D(alpha_den))
    return (D(6) / D(5)) * (lnN ** w) / (D(fac) * Na)


def baker_triple_root(w: int):
    """Upper root y of y/2 = ln(6/5) + w ln(3y/2) - ln(w!), y = ln X.
    Returns (lo, hi, y_mid) with f(lo)<0<f(hi), f(y)=LHS-ln(RHS)."""
    fac = math.factorial(w)

    def f(y):
        return y / 2 - ((D(6) / D(5)).ln() + w * ((D(3) / D(2)) * y).ln()
                        - D(fac).ln())

    lo = D(2 * w)
    assert f(lo) < 0, (w, f(lo))
    hi = D(2 * w + 10)
    while f(hi) < 0:
        hi *= 2
    for _ in range(130):
        mid = (lo + hi) / 2
        if f(mid) < 0:
            lo = mid
        else:
            hi = mid
    return lo, hi, (lo + hi) / 2


def G_baker(w: int, X: Decimal) -> Decimal:
    """(1.44 (1.5 ln X)^(2w)) / ((w!)^2 X)."""
    fac = math.factorial(w)
    return D("1.44") * ((D("1.5") * X.ln()) ** (2 * w)) / (D(fac * fac) * X)


def section_baker() -> dict:
    print("\n" + "=" * 78)
    print("5. BAKER (2004) BOUND")
    print("   c < (6/5) N (ln N)^omega / omega!,  N = rad(abc), omega = omega(N).")
    print("=" * 78)
    out = {}

    # ---- effective K relative to c < K N^(4/3) at eps=1/3 ----
    print("\n(a) Effective K_eff(N,omega) = (6/5)(ln N)^omega / (omega! N^(1/3))")
    print("    such that Baker implies c < K_eff N^(4/3)  (eps=1/3).")
    print("    Table values are Decimal(60-digit) evaluations.\n")
    header = "  omega |"
    for N_exp in (14, 21, 42):
        header += f"   N=10^{N_exp:<2d}"
    print(header)
    print("  " + "-" * (len(header) - 2))
    keff_tab = {}
    for w in range(3, 21):
        row = f"   {w:2d}   |"
        keff_tab[w] = {}
        for N_exp in (14, 21, 42):
            v = keff(N_exp, w, 1, 3)
            keff_tab[w][N_exp] = v
            row += f"  {v:.3E}"
        print(row)

    print("\n    Threshold omega (largest omega with K_eff <= T):")
    for N_exp in (14, 21, 42):
        line = f"      N=10^{N_exp}: "
        for T in (9, 56, 630):
            ws = [w for w in range(3, 21) if keff(N_exp, w, 1, 3) <= T]
            line += f"K<={T}: w<={max(ws) if ws else 'none'};  "
        print(line)

    print("\n    Uniform-in-N supremum: max_N K_eff = (6/5)(3w)^w/(w! e^w).")
    for w in range(3, 9):
        sup = 1.2 * (3 * w) ** w / (math.factorial(w) * math.e ** w)
        print(f"      w={w}: sup K_eff(1/3) = {sup:.4f}")
    print("    => uniformly over all N, Baker gives c < K N^(4/3) with K<=9 only for")
    print("       omega <= 3, and with K<=56 only for omega <= 5.")

    print("\n    Analogous effective K for eps=1/4 and eps=1/5 (relative to c<K N^(1+eps)):")
    for (an, ad, name) in [(1, 4, "1/4"), (1, 5, "1/5")]:
        for N_exp in (14, 21, 42):
            line = f"      N=10^{N_exp}, eps={name}: "
            for T in (9, 56, 630):
                ws = [w for w in range(3, 21) if keff(N_exp, w, an, ad) <= T]
                line += f"K<={T}: w<={max(ws) if ws else 'none'};  "
            print(line)

    # ---- direct triple cutoff from Baker ----
    print("\n(b) Direct Baker triple cutoff.  For a strong triple, c=X^2 and")
    print("    R = rad(...) < X^(3/2).  Hence a necessary condition is")
    print("       X^(1/2) < (6/5) ((3/2) ln X)^omega / omega!.")
    print("    Upper crossing y = ln X (bracketed; width < 1e-20):")
    print("\n      omega |    y = ln X    |       X < exp(y)       | <=1e14? | <=1e13?")
    tri_tab = {}
    for w in range(3, 21):
        lo, hi, y = baker_triple_root(w)
        U = y.exp()
        Ulo, Uhi = lo.exp(), hi.exp()
        ok14 = Uhi < D(10) ** 14
        ok13 = Uhi < D(10) ** 13
        tri_tab[w] = {"y": str(y), "U": float(U), "U_lo": str(Ulo),
                      "U_hi": str(Uhi), "le_1e14": bool(ok14),
                      "le_1e13": bool(ok13)}
        print(f"       {w:2d}  | {y:.10f} | {U:.6E} | {str(ok14):7s} | {str(ok13):7s}")
    print("\n    omega range where Baker forces X <= 1e14: {3,4,5}.")
    print("    For omega=6 the upper crossing is X=%.6E > 1e14; the bound is already" % tri_tab[6]["U"])
    print("    too weak.  For omega=3..5 the bounds are respectively ~7e6, ~3.5e9, ~1.9e12.")
    print("    Feasible omega: N=R<X^(3/2).  For X<=1e14 this allows omega<=16")
    print("    (primorial_16=3.2589e19 <= 1e21 < primorial_17=1.9228e21); hence")
    print("    omega=6..16 are not covered by Baker.  For N<=1e42 one can have omega<=27.")

    # ---- Baker CubePair ----
    print("\n(c) Baker for CubePair.  From (ab) R^2 < X^3 and Baker,")
    print("       ab * X < 1.44 * ((3/2) ln X)^(2 omega) / (omega!)^2.")
    print("    The right side divided by X is G_omega(X); its maximum is at X=e^(2 omega):")
    print("       max G_omega = 1.44 * (3 omega)^(2 omega) / ((omega!)^2 e^(2 omega)).")
    for w in range(3, 11):
        fac = math.factorial(w)
        Gmax = 1.44 * (3 * w) ** (2 * w) / ((fac ** 2) * math.e ** (2 * w))
        print(f"       omega={w}: max G = {Gmax:.4f}")
    print("    Even for omega=3 the maximum is 52.69 > 30, so the bare Baker inequality")
    print("    does NOT force ab <= 30.  With X = a^3 s^2 + 1 and Entry 030:")
    print("      omega=3: only ab in {31,39,47} could in principle fit;")
    print("        (31,1): X>=29792, G_3(29792)=18.28 < 31 (excluded);")
    print("        (47,1): X>=103824, G_3(103824)=10.42 < 47 (excluded);")
    print("        (39,1): X>=59320,  G_3(59320)=13.54 < 39 (excluded);")
    print("        (3,13) with s=2..11 and X=109..3268 satisfies 39 < G_3(X) <= 52.69,")
    print("        and (3,13) is killed by Entry 030 (witness 3).  s>=12 has G<39.")
    print("      omega=4: G_4(29792)=272.86 > 31, so even (31,1) (open for general s)")
    print("        is compatible with the Baker inequality; for omega>=4 the bound fails")
    print("        to force ab<=30.  Hence Baker never gives a uniform disc bound.")
    return {"keff": {str(w): {str(n): str(v) for n, v in d.items()}
                     for w, d in keff_tab.items()},
            "triple_roots": {str(w): d for w, d in tri_tab.items()}}


# ---------------------------------------------------------------------------
# 6. Main
# ---------------------------------------------------------------------------

def main():
    json_out = None
    if "--json" in sys.argv:
        idx = sys.argv.index("--json")
        json_out = Path(sys.argv[idx + 1])

    # Nitaj's triple, also checked in P364ExplicitABCNonexistence.lean.
    a, b, c = 3**18 * 23 * 2269, 17**3 * 29 * 31**8, 2**10 * 5**2 * 7**15
    r = 2 * 3 * 5 * 7 * 17 * 23 * 29 * 31 * 2269
    assert a + b == c and gcd(a, b) == 1 and r**32 % (a*b*c) == 0
    excluded = {q: iroot((c**q - 1) // r**(q+1), q) for q in (3, 4, 5)}
    assert excluded == {3: 131, 4: 1134, 5: 4129}
    print("Nitaj's triple refutes ExplicitAbcAt 1 q K up to these K by q:", excluded)
    result = {"refuted_global_K_up_to_by_q": excluded}
    result["triple"] = section_triple()
    result["disc"] = section_disc()
    result["finite"] = section_finite()
    result["coverage"] = section_coverage()
    result["baker"] = section_baker()

    print("\n" + "=" * 78)
    print("KEY THRESHOLDS (summary)")
    print("=" * 78)
    print("""
  Triple cutoff (X = x+1 <= B), exact K_max:
     eps=1/3 : none for K>=2 (X^0 < K^6 vacuous); K=1 trivial
     eps=1/4 : B=1e14 -> K<=56 (56^8 = 96,717,311,574,016 < 1e14+1)
               B=1e13 -> K<=42 (42^8 = 9,682,651,996,416 < 1e13+1)
     eps=1/5 : B=1e14 -> K<=630 (630^5 = 99,243,654,300,000 < 1e14+1)
               B=1e13 -> K<=398 (398^5 = 9,986,547,231,968 < 1e13+1)

  CubePair discriminant (ab)^2 <= 900, exact K_max:
     eps=1/3 : (ab)^2 < K^3        K<=9   (K=10 allows (31,1))
     eps=1/4 : (ab)^5 X < K^8      K<=8 ab-only; K<=14 coupled (X>=a^3+1)
               with Entry 030 (kills (3,13)): K<=24
     eps=1/5 : (ab)^6 X^2 < K^10   K<=7 ab-only; K<=17 coupled
               with Entry 030: K<=28

  Counterfactual implications (the listed global abc premises are false):
     ExplicitAbcAt 1 4 8   => no triple (only (7,1) with s<=1; 7^3+2=345 not square)
     ExplicitAbcAt 1 4 14  => no triple (only (7,1) s<=15, (3,5) s<=8; none solve)
     ExplicitAbcAt 1 5 7   => no triple (only (7,1) possible, X>=344 contradicts)
     ExplicitAbcAt 1 4 42  => residual (7,1) s<=1295 and (3,5) s<=687, plus 7 other
                              non-b1 pairs; Entry 022 covers b=1 up to 1e13
     ExplicitAbcAt 1 4 56  => X<=1e14; Entry 022 covers all residual b=1 (X<5.8e9);
                              13 non-b=1 pairs with s<=2171
  Coverage warning: Entries 030/041/040/043 alone do NOT cover any nonvacuous
  (ab)^2 threshold, because (7,1,617,11427) and (3,5,715893,332717) are genuine
  endpoint solutions with (ab)^2 = 49 and 225; the middles are non-powerful
  (witnesses 29 and 19).  Entry 040 covers only (b,s)=(1,1); Entry 059 only (5,1).
""")

    if json_out is not None:
        json_out.parent.mkdir(parents=True, exist_ok=True)
        json_out.write_text(json.dumps(result, indent=2, default=str), encoding="utf-8")
        print(f"Wrote JSON summary to {json_out}")


if __name__ == "__main__":
    main()
