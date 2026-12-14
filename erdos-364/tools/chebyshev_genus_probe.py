"""
Non-brute-force structural & genus analyzer for Erdős Problem #364 (EMW conjecture).
Reproduces the statistics reported in entry 016:
  1. Unconditional genus / quadratic residue obstruction on b*s0^2 - a*r0^2 = 2
     (inherited by the fundamental solution (a0, b0) for all odd indices m >= 1).
  2. Parity distribution and d | y1 anatomy for squarefree d ≡ 7 (mod 8) up to 250000.
"""
import math
from collections import Counter

def sieve_spf(limit):
    spf = list(range(limit + 1))
    for i in range(2, math.isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf

def factor_squarefree(n, spf):
    primes = []
    while n > 1:
        p = spf[n]
        c = 0
        while n % p == 0:
            n //= p
            c += 1
        if c > 1:
            return None
        primes.append(p)
    return primes

def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return -1 if r == p - 1 else r

def pell_fund_pos(D):
    """Exact fundamental solution (x1, y1) of x^2 - D*y^2 = 1 via continued fraction."""
    a0 = math.isqrt(D)
    if a0 * a0 == D:
        return None
    m, d, a = 0, 1, a0
    p_prev, p_curr = 1, a0
    q_prev, q_curr = 0, 1
    period = 0
    while True:
        m = d * a - m
        d = (D - m * m) // d
        a = (a0 + m) // d
        period += 1
        if a == 2 * a0:
            if period % 2 == 0:
                return (p_curr, q_curr)
            else:
                x0, y0 = p_curr, q_curr
                return (x0 * x0 + D * y0 * y0, 2 * x0 * y0)
        p_prev, p_curr = p_curr, a * p_curr + p_prev
        q_prev, q_curr = q_curr, a * q_curr + q_prev

def analyze_genus_obstruction(D_max=50000):
    spf = sieve_spf(D_max)
    total_d = 0
    total_pairs = 0
    surviving_pairs = 0
    d_with_any_surviving_split = 0
    b1_total = 0
    b1_surviving = 0

    for d in range(7, D_max + 1, 8):
        ps = factor_squarefree(d, spf)
        if ps is None:
            continue
        total_d += 1
        k = len(ps)
        d_survives = False
        for mask in range(1 << k):
            a = 1
            b = 1
            pa = []
            pb = []
            for i, p in enumerate(ps):
                if (mask >> i) & 1:
                    a *= p
                    pa.append(p)
                else:
                    b *= p
                    pb.append(p)
            am, bm = a % 8, b % 8
            if not ((am == 7 and bm == 1) or (am == 3 and bm == 5)):
                continue
            total_pairs += 1
            if b == 1:
                b1_total += 1
            ok = True
            for p in pa:
                if legendre(2 * b, p) != 1:
                    ok = False
                    break
            if ok:
                for q in pb:
                    if legendre(-2 * a, q) != 1:
                        ok = False
                        break
            if ok:
                surviving_pairs += 1
                d_survives = True
                if b == 1:
                    b1_surviving += 1
        if d_survives:
            d_with_any_surviving_split += 1

    print(f"Squarefree d ≡ 7 (mod 8) up to {D_max}: {total_d}")
    print(f"Forced mod-8 splits (a,b): {total_pairs}, surviving genus obstruction: {surviving_pairs} ({100.0*(1-surviving_pairs/total_pairs):.2f}% eliminated)")
    print(f"Discriminants with >=1 surviving split: {d_with_any_surviving_split}/{total_d} ({100.0*(1-d_with_any_surviving_split/total_d):.2f}% eliminated)")
    print(f"Case b=1: {b1_surviving}/{b1_total} survive ({100.0*(1-b1_surviving/b1_total):.2f}% eliminated)")

def analyze_m1_ambiguous_split(D_max=250000):
    spf = sieve_spf(D_max)
    parity_counts = Counter()
    div_hits = []
    for d in range(7, D_max + 1, 8):
        ps = factor_squarefree(d, spf)
        if ps is None:
            continue
        x1, y1 = pell_fund_pos(d)
        parity_counts[(x1 % 4, y1 % 2)] += 1
        if y1 % d == 0:
            div_hits.append((d, ps, x1 % 8, y1 % 4, math.gcd(d, x1 - 1), math.gcd(d, x1 + 1), len(str(x1))))
    print("\nFundamental parity distribution (d <= 250000, d ≡ 7 mod 8):")
    for k, v in sorted(parity_counts.items()):
        print(f"  x1 ≡ {k[0]} (mod 4), y1 ≡ {k[1]} (mod 2): {v}")
    print(f"Hits with d | y1: {len(div_hits)}")
    for h in div_hits:
        print(" ", h)

if __name__ == "__main__":
    analyze_genus_obstruction(50000)
    analyze_m1_ambiguous_split(250000)
