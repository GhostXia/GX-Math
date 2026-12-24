#!/usr/bin/env python3
"""
parity-tools/tools/parity_round2_probe.py
Mode-E1 Round 2 Local Micro-Lab (GX-Genesis §6.5 + parity-lab-1218 4-control protocol).
Tests 3 concrete parity-breaking candidates against ALL 4 controls
(primes, global 1+lambda, rough 0.15, rough 0.25):

  1. `proper_band_divisor`: E_{x in S cap (N/2, N)} [ #{d | x : N^0.25 < d <= N^0.5} ]
     (Direct multiplicative Type-II band jump — should crush rough.25 with infinite SNR!)
  2. `shifted_band_reflection`: E_{x in S} [ #{d | (N-x) : N^0.25 < d <= N^0.5} ]
     (Tests whether additive shift N-x preserves or destroys the band-divisor parity gap!)
  3. `twopower_shift_variance`: Blue-Linnik 2-power sumset D_2 = {2^i + 2^j} variance
     Var(A_S) / Mean(A_S)^2 across all 4 controls!
  4. `signed_type2_33_goldbach`: One-sided signed quaternary divisor convolution
     sum_{a1*b1 + a2*b2 = N, a_i,b_i in (N^1/3, N^2/3]} mu(a1)*mu(a2) (Frontier Type-II (3,3)).
"""

import argparse
import math
from typing import Dict, List, Tuple


def sieve_all(limit: int) -> Tuple[List[int], List[int], List[int]]:
    spf = list(range(limit + 1))
    for i in range(2, int(limit ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    lam = [0] * (limit + 1)
    mu = [0] * (limit + 1)
    if limit >= 1:
        lam[1] = 1
        mu[1] = 1
    for n in range(2, limit + 1):
        p = spf[n]
        m = n // p
        lam[n] = -lam[m]
        mu[n] = 0 if m % p == 0 else -mu[m]
    return spf, lam, mu


def build_controls(N: int, spf: List[int], lam: List[int], lo: int = 3) -> Dict[str, List[int]]:
    z15 = max(2, int(N ** 0.15))
    z25 = max(2, int(N ** 0.25))
    primes, nu_plus, rough15, rough25 = [], [], [], []
    start = lo if lo % 2 == 1 else lo + 1
    for n in range(start, N, 2):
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


def band_divisor_counts(N: int, d_lo: int, d_hi: int) -> List[int]:
    """For each n <= N, count divisors d | n with d_lo < d <= d_hi."""
    cnt = [0] * (N + 1)
    for d in range(d_lo + 1, d_hi + 1):
        for m in range(d, N + 1, d):
            cnt[m] += 1
    return cnt


def eval_twopower_variance(N: int, S: List[int]) -> float:
    """Blue-Linnik 2-power sumset D_2 = {2^i + 2^j : 1 <= i < j <= L} normalized variance."""
    L = max(3, int(math.log2(N) * 0.6))
    D2 = [((1 << i) + (1 << j)) for i in range(1, L + 1) for j in range(i + 1, L + 1)]
    D2 = [d for d in D2 if d < N]
    if not S or not D2:
        return 0.0
    in_S = [0] * (N + 1)
    for x in S:
        in_S[x] = 1
    # Sample odd m in [N//2, N)
    vals = []
    for m in range((N // 2) | 1, N, 2):
        c = 0
        for d in D2:
            if m > d and in_S[m - d]:
                c += 1
        vals.append(c)
    mu = sum(vals) / len(vals)
    if mu <= 0:
        return 0.0
    var = sum((v - mu) ** 2 for v in vals) / len(vals)
    # Return normalized Fano-like variance ratio Var(A) / mu
    return var / mu


def eval_type2_33_convolution(N: int, mu: List[int]) -> Tuple[int, int, float]:
    """Exact quaternary shifted divisor convolution a1*b1 + a2*b2 = N on (N^(1/3), N^(2/3)]."""
    lo = int(round(N ** (1.0 / 3.0)))
    hi = int(round(N ** (2.0 / 3.0)))
    tau_pos = [0] * (N + 1)
    tau_mu = [0] * (N + 1)
    for a in range(lo + 1, hi + 1):
        ma = mu[a]
        max_b = min(hi, N // a)
        for b in range(lo + 1, max_b + 1):
            m = a * b
            tau_pos[m] += 1
            tau_mu[m] += ma
    signed_conv = sum(tau_mu[m] * tau_mu[N - m] for m in range(1, N))
    pos_conv = sum(tau_pos[m] * tau_pos[N - m] for m in range(1, N))
    return signed_conv, pos_conv, signed_conv / max(1, N)


def run(N_list: List[int]) -> None:
    max_N = max(N_list)
    spf, lam, mu = sieve_all(max_N + 10)
    print("=== GX-Math Mode-E1 Round 2 Four-Control Parity Probe ===\n")

    print("[Probe 3A] Direct Band-Divisor Count on (N/2, N): d in (N^0.25, N^0.5]")
    print(f"{'N':>8} | {'primes':>9} | {'nu_plus':>9} | {'rough.15':>9} | {'rough.25':>9} | {'r25 - p':>9}")
    print("-" * 68)
    for N in N_list:
        d_lo = int(N ** 0.25)
        d_hi = int(N ** 0.5)
        bdc = band_divisor_counts(N, d_lo, d_hi)
        ctrls = build_controls(N, spf, lam, lo=N // 2)
        mp = sum(bdc[x] for x in ctrls["primes"]) / max(1, len(ctrls["primes"]))
        mg = sum(bdc[x] for x in ctrls["global_nu_plus"]) / max(1, len(ctrls["global_nu_plus"]))
        m15 = sum(bdc[x] for x in ctrls["rough_015"]) / max(1, len(ctrls["rough_015"]))
        m25 = sum(bdc[x] for x in ctrls["rough_025"]) / max(1, len(ctrls["rough_025"]))
        print(f"{N:8d} | {mp:9.5f} | {mg:9.5f} | {m15:9.5f} | {m25:9.5f} | {m25 - mp:+9.5f}")

    print("\n[Probe 3B] Shifted Goldbach Reflection E_{x in S}[bdc(N - x)]")
    print(f"{'N':>8} | {'primes':>9} | {'nu_plus':>9} | {'rough.15':>9} | {'rough.25':>9} | {'p - r25':>9}")
    print("-" * 68)
    for N in N_list:
        d_lo = int(N ** 0.25)
        d_hi = int(N ** 0.5)
        bdc = band_divisor_counts(N, d_lo, d_hi)
        ctrls = build_controls(N, spf, lam, lo=3)
        mp = sum(bdc[N - x] for x in ctrls["primes"]) / max(1, len(ctrls["primes"]))
        mg = sum(bdc[N - x] for x in ctrls["global_nu_plus"]) / max(1, len(ctrls["global_nu_plus"]))
        m15 = sum(bdc[N - x] for x in ctrls["rough_015"]) / max(1, len(ctrls["rough_015"]))
        m25 = sum(bdc[N - x] for x in ctrls["rough_025"]) / max(1, len(ctrls["rough_025"]))
        print(f"{N:8d} | {mp:9.5f} | {mg:9.5f} | {m15:9.5f} | {m25:9.5f} | {mp - m25:+9.5f}")

    print("\n[Probe 3C] Blue-Linnik 2-Power Sumset Shift Variance (Var/Mean) vs 4 Controls")
    print(f"{'N':>8} | {'primes':>9} | {'nu_plus':>9} | {'rough.15':>9} | {'rough.25':>9} | {'p - r25':>9}")
    print("-" * 68)
    for N in N_list:
        ctrls = build_controls(N, spf, lam, lo=3)
        vp = eval_twopower_variance(N, ctrls["primes"])
        vg = eval_twopower_variance(N, ctrls["global_nu_plus"])
        v15 = eval_twopower_variance(N, ctrls["rough_015"])
        v25 = eval_twopower_variance(N, ctrls["rough_025"])
        print(f"{N:8d} | {vp:9.5f} | {vg:9.5f} | {v15:9.5f} | {v25:9.5f} | {vp - v25:+9.5f}")

    print("\n[Probe 3D] Frontier Type-II (3,3) Signed Quaternary Convolution (a1*b1 + a2*b2 = N)")
    print(f"{'N':>8} | {'signed':>12} | {'pos_total':>12} | {'signed/N':>10} | {'ratio':>10}")
    print("-" * 64)
    for N in N_list:
        s_conv, p_conv, s_over_n = eval_type2_33_convolution(N, mu)
        print(f"{N:8d} | {s_conv:12d} | {p_conv:12d} | {s_over_n:+10.5f} | {s_conv/max(1,p_conv):+10.5f}")


def main() -> None:
    parser = argparse.ArgumentParser(description="Mode-E1 Round 2 Four-Control Probe")
    parser.add_argument("--ns", type=int, nargs="+", default=[2000, 10000, 50000, 200000])
    args = parser.parse_args()
    run(args.ns)


if __name__ == "__main__":
    main()
