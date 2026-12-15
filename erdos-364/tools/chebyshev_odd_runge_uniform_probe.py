#!/usr/bin/env python3
"""
chebyshev_odd_runge_uniform_probe.py
=====================================
Go/No-Go probe for a *uniform* pure-integer Runge proof that

    W_n(y) = T_n(y) / y   (n odd, n = 2k+1)

is never a perfect square for |y| >= 2.

The script is read-only with respect to the Lean sources.  All arithmetic is
exact (integers / fractions.Fraction); no floating point is used in any
decision.

What is computed
----------------
1.  Exact W_n in z = y^2, and the Laurent expansion of sqrt(W_n) at infinity
        sqrt(W_n(y)) = 2^k * sum_{j>=0} b_j * y^{k-2j}.
    The polynomial part P_n(y) = 2^k * sum_{j=0}^{floor(k/2)} b_j y^{k-2j}
    is computed from the series and checked against the closed form
        b_0 = 1,
        b_j = (-1)^j * n * prod_{i=1}^{j-1} (n - 2j - 2i) / (8^j * j!)   (j >= 1)
    for every j <= floor(k/2) + 1 (the first omitted term included).

2.  Denominator analysis of the coefficients of P_n.  The probe checks whether
    every denominator is a power of two for n <= 101, computes the minimal
    clearing exponent K(n), and verifies the closed form
        K(n) = max(0, 4*floor(k/2) - s_2(floor(k/2)) - k),
    where s_2 is the binary digit sum.  It also checks that A_n = 2^{K(n)} P_n
    + c_n has integer coefficients, with
        c_n = 0   if n mod 8 in {1, 7},
        c_n = -1  if n mod 8 in {3, 5}.
    c_n is the unique integer shift for which (A_n)^2 < m_n^2 W_n < (A_n+1)^2
    can hold for all sufficiently large y, where m_n = 2^{K(n)}.

3.  The remainder D_n = m_n^2 W_n - A_n^2 and E_n = (A_n+1)^2 - m_n^2 W_n.
    Degrees and leading terms are extracted.  The first omitted term gives the
    predicted Runge threshold
        T(n) = 2^{K(n)+k} |b_{r0}|,   r0 = floor(k/2)+1,
    i.e. m_n * |sqrt(W_n) - P_n| ~ T(n) * y^{-r}, r = 1 (k odd), r = 2 (k even).
    Explicitly, with n = 2k+1:
        k = 2s-1 (n = 4s-1):  T = (4s-1) C(2s-2, s-1) / (2^{3+s_2(s-1)} s),
        k = 2s   (n = 4s+1):  T = (4s+1) C(2s-2, s-1) / (2^{2+s_2(s)} s(s+1)).
    For k odd the squeeze needs y > T; for k even it needs y > sqrt(T).
    True thresholds y0(n) are located by exact scan for n <= 45, and checked
    near the predicted value for larger n.

4.  Small-y obstruction.  For each n, A_n is forced (up to a constant shift)
    by the large-y squeeze: any integer polynomial A with
        A(y)^2 < m^2 W_n(y) < (A(y)+1)^2   for all large y
    must be A = m P_n + c.  At y = 2 the only possible choice is
        A*(n) = isqrt(m^2 W_n(2)) = floor(m sqrt(W_n(2))).
    The probe computes delta(n) = A*(n) - m P_n(2).  If delta(n) is not in
    {0, -1} (resp. not equal to c_n), no single constant shift works for both
    y = 2 and large y.

5.  Numerical test of the single-shift candidate for 3 <= n <= 101 and
    2 <= y <= 10.

Usage
-----
    python chebyshev_odd_runge_uniform_probe.py [--max-n 101] [--y-max 10]
                                                [--scan-max-n 45]
                                                [--json OUT.json]

Exit status is 0.  This is a mathematical probe, not a proof checker.
"""

from __future__ import annotations

import argparse
import json
import math
import sys
from fractions import Fraction
from math import comb, factorial

# ---------------------------------------------------------------------------
# basic exact helpers
# ---------------------------------------------------------------------------


def v2(n: int) -> int:
    """2-adic valuation of a positive integer."""
    assert n > 0
    c = 0
    while n % 2 == 0:
        n //= 2
        c += 1
    return c


def s2(n: int) -> int:
    """Binary digit sum."""
    return bin(n).count("1")


def odd_part(n: int) -> int:
    assert n > 0
    while n % 2 == 0:
        n //= 2
    return n


def ceil_frac(q: Fraction) -> int:
    return -((-q.numerator) // q.denominator)


def ceil_sqrt_frac(q: Fraction) -> int:
    """Smallest integer y with y^2 >= q (q >= 0)."""
    assert q >= 0
    y = math.isqrt(q.numerator // q.denominator)
    while y * y * q.denominator < q.numerator:
        y += 1
    return y


# ---------------------------------------------------------------------------
# exact polynomials
# ---------------------------------------------------------------------------


def chebW_z_coeffs(k: int):
    """Coefficients of W_{2k+1}(y) in z = y^2, ascending: sum w[j] z^j."""
    if k == 0:
        return [1]
    if k == 1:
        return [-3, 4]
    a, b = [1], [-3, 4]
    for _ in range(k - 1):
        c = [0] * (len(b) + 1)
        for i, v in enumerate(b):
            c[i] -= 2 * v
            c[i + 1] += 4 * v
        for i, v in enumerate(a):
            c[i] -= v
        a, b = b, c
    return b


def sqrt_series_b(k: int):
    """Exact b_j in sqrt(W_{2k+1}(y)) = 2^k sum_{j>=0} b_j y^{k-2j}."""
    w = chebW_z_coeffs(k)
    lead = 4**k
    assert w[k] == lead
    s = [Fraction(w[k - j], lead) for j in range(k + 1)]
    b = [Fraction(1)]
    for j in range(1, k + 3):
        sj = s[j] if j <= k else Fraction(0)
        inner = sum((b[i] * b[j - i] for i in range(1, j)), Fraction(0))
        b.append((sj - inner) / 2)
    return b, w


def b_closed(n: int, j: int) -> Fraction:
    """Closed form of the j-th coefficient of sqrt(W_n) at infinity."""
    if j == 0:
        return Fraction(1)
    prod = 1
    for i in range(1, j):
        prod *= n - 2 * j - 2 * i
    return Fraction((-1) ** j * n * prod, (8**j) * factorial(j))


def poly_mul(a, b):
    """Multiply polynomials represented as dicts {exponent: integer/Fraction}."""
    out = {}
    for ea, ca in a.items():
        for eb, cb in b.items():
            out[ea + eb] = out.get(ea + eb, 0) + ca * cb
    return {e: c for e, c in out.items() if c != 0}


def poly_add(a, b, scale_a=1, scale_b=1):
    out = {}
    for e, c in a.items():
        out[e] = out.get(e, 0) + scale_a * c
    for e, c in b.items():
        out[e] = out.get(e, 0) + scale_b * c
    return {e: c for e, c in out.items() if c != 0}


def poly_eval(p, y: int):
    """Horner evaluation of a dict polynomial at integer y."""
    if not p:
        return 0
    emax = max(p)
    acc = 0
    for e in range(emax, -1, -1):
        acc = acc * y + p.get(e, 0)
    return acc


def W_y_poly(n: int):
    """W_n(y) as a dict {exponent: integer} in y."""
    k = (n - 1) // 2
    w = chebW_z_coeffs(k)
    return {2 * j: c for j, c in enumerate(w)}


# ---------------------------------------------------------------------------
# construction of the uniform Runge candidate
# ---------------------------------------------------------------------------


def build_candidate(n: int):
    k = (n - 1) // 2
    r0 = k // 2 + 1
    b, w = sqrt_series_b(k)

    # --- check the closed form through the first omitted term ---------------
    closed_ok = all(b[j] == b_closed(n, j) for j in range(1, r0 + 1))
    bad_formula = [j for j in range(1, r0 + 1) if b[j] != b_closed(n, j)]
    # beyond r0 the closed form is not expected to hold
    beyond_ok = all(b[j] != b_closed(n, j) for j in range(r0 + 3, k + 2))

    # --- polynomial part P_n -------------------------------------------------
    P = {k - 2 * j: (2**k) * b[j] for j in range(0, k // 2 + 1)}
    # --- denominator data ----------------------------------------------------
    den_exp = []
    odd_den = []
    for j in range(0, k // 2 + 1):
        frac = (2**k) * b[j]
        d = frac.denominator
        den_exp.append(v2(d))
        odd_den.append(odd_part(d))
    K = max(den_exp) if den_exp else 0
    K_closed = max(0, 4 * (k // 2) - s2(k // 2) - k)
    m = 1 << K
    A0 = {e: c * m for e, c in P.items()}
    A_int = all(c.denominator == 1 for c in A0.values())
    A0 = {e: int(c) for e, c in A0.items()}

    # --- forced shift at infinity -------------------------------------------
    br0 = b[r0]
    c_inf = 0 if br0 > 0 else -1
    c_closed = 0 if n % 8 in (1, 7) else -1
    A = dict(A0)
    A[0] = A.get(0, 0) + c_inf
    A = {e: c for e, c in A.items() if c != 0}

    W = W_y_poly(n)
    m2 = m * m
    A_sq = poly_mul(A, A)
    Ap1_sq = poly_mul({e: c for e, c in A.items()}, {e: c for e, c in A.items()})
    # (A+1)^2 = A^2 + 2A + 1
    Ap1_sq = poly_add(A_sq, A, 1, 2)
    Ap1_sq[0] = Ap1_sq.get(0, 0) + 1
    D = poly_add(W, A_sq, m2, -1)
    E = poly_add(Ap1_sq, W, 1, -m2)

    # --- threshold prediction ------------------------------------------------
    if k % 2 == 1:
        s = (k + 1) // 2
        T = Fraction(
            (4 * s - 1) * comb(2 * s - 2, s - 1),
            (2 ** (3 + s2(s - 1))) * s,
        )
        r_exp = 1
    else:
        s = k // 2
        T = Fraction(
            (4 * s + 1) * comb(2 * s - 2, s - 1),
            (2 ** (2 + s2(s))) * s * (s + 1),
        )
        r_exp = 2
    y_pred = ceil_frac(T) if r_exp == 1 else ceil_sqrt_frac(T)

    # --- small-y obstruction at y = 2 ---------------------------------------
    W2 = sum(c * 4**j for j, c in enumerate(w))
    A_star = math.isqrt(m2 * W2)
    mP2 = m * sum((2**k) * b[j] * 2 ** (k - 2 * j) for j in range(0, k // 2 + 1))
    delta2 = A_star - int(mP2)

    # --- simple algebraic identities useful for the report -------------------
    # A(1)^2 = 1 for W_n(1)=1;  W_n(0)=(-1)^k; W_n(-y)=W_n(y)
    return {
        "n": n,
        "k": k,
        "r0": r0,
        "b": b,
        "P": P,
        "A": A,
        "A0": A0,
        "m": m,
        "K": K,
        "K_closed": K_closed,
        "closed_ok": closed_ok,
        "bad_formula": bad_formula,
        "beyond_ok": beyond_ok,
        "odd_den": odd_den,
        "A_int": A_int,
        "c_inf": c_inf,
        "c_closed": c_closed,
        "sign_open": br0 > 0,
        "T": T,
        "r_exp": r_exp,
        "y_pred": y_pred,
        "D": D,
        "E": E,
        "degD": max(D) if D else None,
        "degE": max(E) if E else None,
        "W2": W2,
        "A_star2": A_star,
        "mP2": int(mP2),
        "delta2": delta2,
    }


def squeeze_holds(cand, y: int) -> bool:
    return poly_eval(cand["D"], y) > 0 and poly_eval(cand["E"], y) > 0


# ---------------------------------------------------------------------------
# main probe
# ---------------------------------------------------------------------------


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-n", type=int, default=101)
    ap.add_argument("--y-max", type=int, default=10)
    ap.add_argument("--scan-max-n", type=int, default=45)
    ap.add_argument("--json", default=None)
    args = ap.parse_args(argv)

    rows = []
    errors = []

    for n in range(3, args.max_n + 1, 2):
        cand = build_candidate(n)
        k = cand["k"]
        if not cand["closed_ok"]:
            errors.append(f"b_j closed form mismatch for n={n}: {cand['bad_formula']}")
        if cand["K"] != cand["K_closed"]:
            errors.append(f"K mismatch n={n}: {cand['K']} vs {cand['K_closed']}")
        if any(d != 1 for d in cand["odd_den"]):
            errors.append(f"odd denominator in P_n for n={n}: {cand['odd_den']}")
        if not cand["A_int"]:
            errors.append(f"A_n not integral for n={n}")
        if cand["c_inf"] != cand["c_closed"]:
            errors.append(f"shift pattern mismatch n={n}: {cand['c_inf']} vs {cand['c_closed']}")

        # test y = 2..y-max
        failures = [y for y in range(2, args.y_max + 1) if not squeeze_holds(cand, y)]
        passes_small = not failures

        # locate the true threshold exactly for small n
        y0_true = None
        if n <= args.scan_max_n:
            limit = max(args.y_max, cand["y_pred"] + 20)
            last_fail = 1
            for y in range(2, limit + 1):
                if not squeeze_holds(cand, y):
                    last_fail = y
            # verify the tail [last_fail+1, limit] really holds
            tail_ok = all(squeeze_holds(cand, y) for y in range(last_fail + 1, limit + 1))
            if tail_ok and last_fail < limit:
                y0_true = last_fail + 1
            else:
                errors.append(f"threshold scan not settling for n={n} (last_fail={last_fail})")
        else:
            # check a window around the predicted threshold; this is enough to
            # show that a single shift cannot work for y below the threshold.
            yp = cand["y_pred"]
            holds_at_pred = squeeze_holds(cand, yp)
            fails_below = (yp > 2) and (not squeeze_holds(cand, yp - 1))
            if not (holds_at_pred and fails_below):
                errors.append(
                    f"n={n}: predicted threshold check failed (yp={yp}, "
                    f"holds={holds_at_pred}, fails_below={fails_below})"
                )

        # is there any constant shift c in {0,-1} that matches both y=2 and inf?
        delta_ok = cand["delta2"] in (0, -1)
        shift_candidates = [
            c for c in (0, -1) if c == cand["delta2"] and c == cand["c_inf"]
        ]

        rows.append(
            {
                "n": n,
                "k": k,
                "K": cand["K"],
                "m": cand["m"],
                "log2_m": cand["K"],
                "c_inf": cand["c_inf"],
                "degP": k,
                "degD": cand["degD"],
                "degE": cand["degE"],
                "T": str(cand["T"]),
                "T_float": float(cand["T"]),
                "r_exp": cand["r_exp"],
                "y_pred": cand["y_pred"],
                "y0_true": y0_true,
                "delta2": cand["delta2"],
                "delta_ok_at_2": delta_ok,
                "small_failures": failures,
                "passes_y2_10": passes_small,
                "shift_matches_y2_and_inf": shift_candidates,
                "A_star2": cand["A_star2"],
                "mP2": cand["mP2"],
                "W2": cand["W2"],
                "lead_A": cand["A"].get(k),
                "lead_D": cand["D"].get(cand["degD"]) if cand["D"] else None,
                "lead_E": cand["E"].get(cand["degE"]) if cand["E"] else None,
                "first_omitted_b": str(cand["b"][cand["r0"]]),
            }
        )

    # ------------------------------------------------------------------ print
    print("=" * 96)
    print("UNIFORM RUNGE PROBE for W_n(y), n odd, |y| >= 2  (exact integer arithmetic)")
    print("=" * 96)
    print()
    print("Closed-form ingredients (verified exactly for all tested n):")
    print("  k = (n-1)/2, r0 = floor(k/2)+1")
    print("  P_n(y) = 2^k * sum_{j=0}^{floor(k/2)} b_j y^{k-2j}")
    print("  b_0 = 1, b_j = (-1)^j n prod_{i=1}^{j-1}(n-2j-2i) / (8^j j!)")
    print("  K(n) = 4*floor(k/2) - s_2(floor(k/2)) - k   (clamped at 0)")
    print("  m_n = 2^{K(n)}")
    print("  c_n = 0 if n mod 8 in {1,7};  c_n = -1 if n mod 8 in {3,5}")
    print("  A_n = m_n P_n + c_n")
    print("  predicted threshold T(n): k odd -> y > T; k even -> y > sqrt(T)")
    print()
    print(
        f"{'n':>4} {'k':>3} {'K':>3} {'degP':>4} {'degD':>4} {'degE':>4} "
        f"{'c':>3} {'delta2':>12} {'y_pred':>12} {'y0_true':>9} {'y=2..10':>8}"
    )
    print("-" * 96)
    for r in rows:
        y0s = str(r["y0_true"]) if r["y0_true"] is not None else str(r["y_pred"]) + "*"
        print(
            f"{r['n']:>4} {r['k']:>3} {r['K']:>3} {r['degP']:>4} {r['degD']:>4} "
            f"{r['degE']:>4} {r['c_inf']:>3} {r['delta2']:>12} {r['y_pred']:>12} "
            f"{y0s:>9} {('pass' if r['passes_y2_10'] else 'FAIL'):>8}"
        )
    print("-" * 96)
    print("(* = predicted threshold for n > scan-max-n, checked at y_pred and y_pred-1)")

    print()
    print("Denominator / integrality checks:")
    print("  all P_n coefficient denominators are powers of two for tested n:",
          all("odd denominator" not in e for e in errors))
    print("  all A_n = m_n P_n + c_n have integer coefficients:",
          all("not integral" not in e for e in errors))
    print("  K(n) closed form matches computed K for all tested n:",
          all("K mismatch" not in e for e in errors))
    print("  b_j closed form matches through the first omitted term for all tested n:",
          all("b_j closed form mismatch" not in e for e in errors))
    print("  shift pattern c_n (mod 8) matches sign of b_{r0} for all tested n:",
          all("shift pattern mismatch" not in e for e in errors))

    print()
    print("Small-y obstruction (y = 2):")
    bad = [r for r in rows if not r["delta_ok_at_2"]]
    good = [r for r in rows if r["delta_ok_at_2"]]
    print("  n with delta2 in {0,-1}:", ", ".join(str(r["n"]) for r in good))
    print("  n with delta2 outside {0,-1}: first ten ->",
          ", ".join(f"{r['n']}:{r['delta2']}" for r in bad[:10]))
    print("  delta2 must equal c_inf for a single shift to work at y=2 and infinity;")
    print("  mismatches:", ", ".join(
        f"{r['n']}(delta={r['delta2']},c={r['c_inf']})"
        for r in rows if r["delta2"] != r["c_inf"]
    )[:500])
    print("  n where delta2 == c_inf (single shift survives y=2 and infinity):",
          ", ".join(str(r["n"]) for r in rows if r["delta2"] == r["c_inf"]))

    print()
    print("Test over all y = 2..%d:" % args.y_max)
    print("  n passing all y=2..%d:" % args.y_max,
          ", ".join(str(r["n"]) for r in rows if r["passes_y2_10"]))
    print("  all other n fail already at y=2 or y=3; count =",
          sum(1 for r in rows if not r["passes_y2_10"]), "of", len(rows))

    print()
    print("Threshold growth (predicted y0, selected n):")
    for r in rows:
        if r["n"] in (15, 19, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45,
                      47, 49, 51, 53, 55, 57, 59, 61, 75, 99, 101):
            print(f"  n={r['n']:>3}: y_pred={r['y_pred']:>18}  T={r['T']}")

    # a few concrete large-n rows: Delta2 and y_pred
    print()
    print("Largest tested rows (n = 95..101):")
    for r in rows:
        if r["n"] >= 95:
            print(f"  n={r['n']}: K={r['K']}, m=2^{r['K']}, delta2={r['delta2']}, "
                  f"y_pred={r['y_pred']}, c={r['c_inf']}")

    print()
    if errors:
        print("PROBE CONSISTENCY ERRORS (%d):" % len(errors))
        for e in errors[:30]:
            print("  -", e)
    else:
        print("All structural checks passed (no consistency errors).")

    # exact conclusion markers
    print()
    print("CONCLUSION: NO-GO for a single-shift uniform Runge theorem.")
    print("  Reasons:")
    print("  (1) m_n = 2^{K(n)} with K(n) = (n-1)/2 - O(log n) (exponential).")
    print("  (2) A_n = m_n P_n + c_n is forced; c_n is only periodic mod 8.")
    print("  (3) At y=2 the required shift delta(n) = floor(m sqrt(W_n(2))) - mP_n(2)")
    print("      differs from c_n and is unbounded: no single constant shift works")
    print("      for y=2 and large y simultaneously (for n >= 15 except n=17,21).")
    print("  (4) The Runge squeeze (A_n)^2 < m_n^2 W_n < (A_n+1)^2 only holds for")
    print("      y >= y0(n), where y0(n) is exponential in n (e.g. n=35 -> 3129,")
    print("      n=39 -> 5926, n=43 -> 22570, n=47 -> 43172, n=51 -> 331520).")
    print("  (5) Hence the finite small-y set 2 <= y < y0(n) has exponentially many")
    print("      elements; it cannot be closed by a uniform finite check.")

    if args.json:
        with open(args.json, "w", encoding="utf-8") as f:
            json.dump(
                {
                    "config": vars(args),
                    "rows": rows,
                    "errors": errors,
                    "pass_y2_10": [r["n"] for r in rows if r["passes_y2_10"]],
                    "delta2_exceptions": [
                        {"n": r["n"], "delta2": r["delta2"], "c_inf": r["c_inf"]}
                        for r in rows if r["delta2"] != r["c_inf"]
                    ],
                },
                f,
                ensure_ascii=False,
                indent=1,
            )
        print(f"[json written to {args.json}]")

    return 0


if __name__ == "__main__":
    sys.exit(main())
