"""
Tier 2 & Tier 3 local non-brute-force structural checks for Erdős Problem #364:
  - Tier 2: Decomposition of `4 ∤ x1` (d <= 50000, d ≡ 7 mod 8 squarefree) into
            genus-blocked vs genus-passing (higher 2-part / Rédei 4-rank blocked).
  - Tier 3: Middle-term m = 3 probe: generate ONLY powerful a0 (4 | a0, a0 <= 10^6)
            via a0 = 4 * u^2 * v^3 (zero brute-force!), and test if W_1(a0) = 4*a0^2 - 3
            is powerful (or powerful away from prime 3 when 3 | a0).
"""
import math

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

def has_genus_legal_split(ps):
    k = len(ps)
    for mask in range(1 << k):
        a, b = 1, 1
        pa, pb = [], []
        for i, p in enumerate(ps):
            if (mask >> i) & 1:
                a *= p; pa.append(p)
            else:
                b *= p; pb.append(p)
        am, bm = a % 8, b % 8
        if not ((am == 7 and bm == 1) or (am == 3 and bm == 5)):
            continue
        if all(legendre(2 * b, p) == 1 for p in pa) and all(legendre(-2 * a, q) == 1 for q in pb):
            return True
    return False

def tier2_genus_vs_parity(D_max=50000):
    print(f"=== Tier 2: Genus Obstruction vs Actual 4 | x1 Parity (d <= {D_max}) ===")
    spf = sieve_spf(D_max)
    g_pass_4div = 0
    g_pass_not4 = 0
    g_fail_4div = 0
    g_fail_not4 = 0
    for d in range(7, D_max + 1, 8):
        ps = factor_squarefree(d, spf)
        if ps is None:
            continue
        g_ok = has_genus_legal_split(ps)
        x1, y1 = pell_fund_pos(d)
        div4 = (x1 % 4 == 0)
        if g_ok and div4:
            g_pass_4div += 1
        elif g_ok and not div4:
            g_pass_not4 += 1
        elif not g_ok and div4:
            g_fail_4div += 1
        else:
            g_fail_not4 += 1
    total = g_pass_4div + g_pass_not4 + g_fail_4div + g_fail_not4
    print(f"Total squarefree d ≡ 7 mod 8: {total}")
    print(f"  Genus PASS & 4 | x1     : {g_pass_4div} ({100*g_pass_4div/total:.2f}%)")
    print(f"  Genus PASS & 4 ∤ x1     : {g_pass_not4} ({100*g_pass_not4/total:.2f}%)  [higher 2-part / Rédei 4-rank blocked]")
    print(f"  Genus FAIL & 4 | x1     : {g_fail_4div}  [MUST BE 0 by Tier 1 theorem!]")
    print(f"  Genus FAIL & 4 ∤ x1     : {g_fail_not4} ({100*g_fail_not4/total:.2f}%)  [explained 100% by Tier 1 genus obstruction]")

def is_powerful_away_from_3(n):
    while n % 3 == 0:
        n //= 3
    if n == 1:
        return True
    d = 2
    while d * d <= n:
        if n % d == 0:
            c = 0
            while n % d == 0:
                n //= d
                c += 1
            if c < 2:
                return False
        d += 1 if d == 2 else 2
    return n == 1

def tier3_m3_middle_probe(A_max=10**6):
    print(f"\n=== Tier 3: m = 3 Middle-Term W_1(a0) = 4*a0^2 - 3 Probe (powerful a0 <= {A_max}, 4 | a0) ===")
    # Generate powerful a0 = 4 * u^2 * v^3 directly (no brute-force!)
    a0_set = set()
    v = 1
    while 4 * v * v * v <= A_max:
        u = 1
        while 4 * u * u * v * v * v <= A_max:
            a0_set.add(4 * u * u * v * v * v)
            u += 1
        v += 1
    hits_coprime3 = []
    hits_div3 = []
    for a0 in sorted(a0_set):
        w1 = 4 * a0 * a0 - 3
        if a0 % 3 != 0:
            if is_powerful_away_from_3(w1) and (w1 % 3 != 0):
                hits_coprime3.append((a0, w1))
        else:
            if is_powerful_away_from_3(w1):
                hits_div3.append((a0, w1))
    print(f"Generated {len(a0_set)} powerful a0 <= {A_max} with 4 | a0")
    print(f"  3 ∤ a0 & W_1(a0) powerful         : {len(hits_coprime3)} hits -> {hits_coprime3[:5]}")
    print(f"  3 | a0 & W_1(a0)/3 powerful       : {len(hits_div3)} hits -> {hits_div3[:5]}")

if __name__ == "__main__":
    tier2_genus_vs_parity(50000)
    tier3_m3_middle_probe(10**6)
