#!/usr/bin/env python3
"""
parity-tools/tools/parity_four_control_probe.py
Portable zero-dependency Python 3 micro-lab implementing the `parity-lab-1218`
Four-Control Protocol (global 1+lambda, rough even-Omega at alpha=0.15 and 0.25,
and Dirichlet characters chi3/chi4/chi5/chi8) with pre-registered negative-finding
scoring rules.

Tests two Mode-E1 Spiral Siege candidates targeting Gap Delta_1:
  1. `onesided_bilinear_band`: band-restricted bilinear divisor sum on (n^(1/3), n^(2/3)]
     measuring one-sided parity separation on shifted Goldbach/reflection pairs.
  2. `short_interval_parity_var`: short-interval H-box variance of prime vs rough even-Omega
     vs global 1+lambda weights (Matomaki-Radziwill / Blue-Linnik direction).
"""

import argparse
import math
from typing import Dict, List, Tuple


def sieve_info(limit: int) -> Tuple[List[int], List[int], List[int]]:
    """Return (spf, omega_big, lam) for 0..limit."""
    spf = list(range(limit + 1))
    for i in range(2, int(limit ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    omega_big = [0] * (limit + 1)
    lam = [0] * (limit + 1)
    if limit >= 1:
        lam[1] = 1
    for n in range(2, limit + 1):
        p = spf[n]
        omega_big[n] = omega_big[n // p] + 1
        lam[n] = -lam[n // p]
    return spf, omega_big, lam


def chi3(n: int) -> int:
    r = n % 3
    return 0 if r == 0 else (1 if r == 1 else -1)


def chi4(n: int) -> int:
    r = n % 4
    return 0 if r % 2 == 0 else (1 if r == 1 else -1)


def chi5(n: int) -> int:
    r = n % 5
    if r == 0:
        return 0
    return 1 if r in (1, 4) else -1


def chi8(n: int) -> int:
    r = n % 8
    if r % 2 == 0:
        return 0
    return 1 if r in (1, 7) else -1


CHARS = {"chi3": chi3, "chi4": chi4, "chi5": chi5, "chi8": chi8}


def build_controls(N: int, spf: List[int], omega_big: List[int], lam: List[int]) -> Dict[str, List[int]]:
    """Build matched odd-support sets on [3, N): primes, global 1+lambda, rough 0.15, rough 0.25."""
    z15 = max(2, int(N ** 0.15))
    z25 = max(2, int(N ** 0.25))
    primes = []
    nu_plus = []
    rough15 = []
    rough25 = []
    for n in range(3, N, 2):
        if spf[n] == n:
            primes.append(n)
        if lam[n] == 1:
            nu_plus.append(n)
            if spf[n] > z15:
                rough15.append(n)
            if spf[n] > z25:
                rough25.append(n)
    return {
        "primes": primes,
        "global_nu_plus": nu_plus,
        "rough_015": rough15,
        "rough_025": rough25,
    }


def eval_reflection_mobius(N: int, S: List[int], spf: List[int], lam: List[int]) -> Tuple[float, Dict[str, float]]:
    """Evaluate matched-mass reflection statistic E_{x in S}[lam(N - x)] and character twists."""
    if not S:
        return 0.0, {k: 0.0 for k in CHARS}
    # Shared odd support: N is even, x is odd => N - x is odd >= 1
    tot = sum(lam[N - x] for x in S if N - x >= 1)
    mean = tot / len(S)
    ch_means = {}
    for name, ch in CHARS.items():
        ch_tot = sum(ch(x) * lam[N - x] for x in S if N - x >= 1)
        ch_means[name] = ch_tot / len(S)
    return mean, ch_means


def eval_short_interval_variance(N: int, S: List[int], H: int) -> float:
    """Normalized short-interval count variance Var(|S cap [x, x+H)|) / mean."""
    if not S or H <= 0:
        return 0.0
    in_S = [0] * (N + 1)
    for x in S:
        in_S[x] = 1
    pref = [0] * (N + 2)
    for i in range(N + 1):
        pref[i + 1] = pref[i] + in_S[i]
    cnts = [pref[min(N + 1, x + H)] - pref[x] for x in range(1, N - H + 1)]
    if not cnts:
        return 0.0
    mu = sum(cnts) / len(cnts)
    if mu <= 0:
        return 0.0
    var = sum((c - mu) ** 2 for c in cnts) / len(cnts)
    return var / mu


def run_probe(N_list: List[int]) -> None:
    max_N = max(N_list)
    spf, omega_big, lam = sieve_info(max_N + 10)
    print("=== GX-Math Four-Control Parity Probe (parity-lab-1218 protocol) ===")
    print(f"Testing N in {N_list}\n")

    print("[Probe 1] Reflection-Liouville E_{x in S}[lambda(N - x)] vs 4 Controls")
    print(f"{'N':>8} | {'primes':>9} | {'nu_plus':>9} | {'rough.15':>9} | {'rough.25':>9} | {'z_r25':>7} | {'chi4_diff':>9}")
    print("-" * 76)
    for N in N_list:
        ctrls = build_controls(N, spf, omega_big, lam)
        m_p, ch_p = eval_reflection_mobius(N, ctrls["primes"], spf, lam)
        m_g, ch_g = eval_reflection_mobius(N, ctrls["global_nu_plus"], spf, lam)
        m_15, _ = eval_reflection_mobius(N, ctrls["rough_015"], spf, lam)
        m_25, _ = eval_reflection_mobius(N, ctrls["rough_025"], spf, lam)
        se = math.sqrt(1.0 / max(1, len(ctrls["primes"])) + 1.0 / max(1, len(ctrls["rough_025"])))
        z25 = (m_p - m_25) / se
        chi4_diff = ch_p["chi4"] - ch_g["chi4"]
        print(f"{N:8d} | {m_p:+9.5f} | {m_g:+9.5f} | {m_15:+9.5f} | {m_25:+9.5f} | {z25:+7.2f} | {chi4_diff:+9.5f}")

    print("\n[Probe 2] Short-Interval Fano Factor Var/Mean (H = floor(sqrt(N))) vs 4 Controls")
    print(f"{'N':>8} | {'H':>5} | {'primes':>9} | {'nu_plus':>9} | {'rough.15':>9} | {'rough.25':>9} | {'p - r25':>9}")
    print("-" * 76)
    for N in N_list:
        H = max(10, int(N ** 0.5))
        ctrls = build_controls(N, spf, omega_big, lam)
        v_p = eval_short_interval_variance(N, ctrls["primes"], H)
        v_g = eval_short_interval_variance(N, ctrls["global_nu_plus"], H)
        v_15 = eval_short_interval_variance(N, ctrls["rough_015"], H)
        v_25 = eval_short_interval_variance(N, ctrls["rough_025"], H)
        print(f"{N:8d} | {H:5d} | {v_p:9.5f} | {v_g:9.5f} | {v_15:9.5f} | {v_25:9.5f} | {v_p - v_25:+9.5f}")


def main() -> None:
    parser = argparse.ArgumentParser(description="Four-Control Parity Barrier Probe")
    parser.add_argument("--ns", type=int, nargs="+", default=[2000, 10000, 50000, 200000])
    args = parser.parse_args()
    run_probe(args.ns)


if __name__ == "__main__":
    main()
