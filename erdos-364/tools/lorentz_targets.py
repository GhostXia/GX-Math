"""Entries 074 and 079. Exact and projective Pell targets, before the third-term test."""

from math import gcd, isqrt


def traces(n):
    return n, 2*n - 1, 2*n + 1


def degree(n, m):
    """Minimum field degree for distinct positive centers divisible by four."""
    if not (n > 0 and m > 0 and n % 4 == m % 4 == 0 and n != m):
        raise ValueError("expected distinct positive multiples of four")
    span = [1]
    for a in (n-1, n+1, m-1, m, m+1):
        d = n*a // gcd(n, a)**2
        if not any(isqrt(d*b)**2 == d*b for b in span):
            span += [d*b // gcd(d, b)**2 for b in span]
    return len(span)


def chebyshev(k, x):
    a, b = 1, x
    for _ in range(1, k):
        a, b = b, 2*x*b - a
    return b


def earlier_traces(x):
    """Recover the least Pell trace by maximal Chebyshev index, without factoring."""
    for k in range(x.bit_length() - 1, 1, -1):
        lo, hi = 2, 1 << ((x.bit_length() + k - 1) // k)
        while lo <= hi:
            t = (lo + hi) // 2
            value = chebyshev(k, t)
            if value < x:
                lo = t + 1
            elif value > x:
                hi = t - 1
            else:
                a, b = 1, t
                for _ in range(1, k):
                    yield b
                    a, b = b, 2*t*b - a
                return


def projective_targets(n):
    """All strict ray drops over fields of degree ≤ 4, from shared trace classes."""
    if n < 4 or n % 4:
        raise ValueError("center must be a positive multiple of four")
    out = set()
    for x in traces(n):
        for y in earlier_traces(x):
            for m in (y, (y+1)//2, (y-1)//2):
                if 0 < m < n and m % 4 == 0 and y in traces(m):
                    out.add(m)
    return sorted(out)


def targets(n):
    """Entry 074: unscaled drops of degree ≤ 8."""
    return [m for m in projective_targets(n) if degree(n, m) == 8]


def power_drops(n):
    """Direct-power subfamily. Assumes the corresponding source pair is powerful.

    Yield (source trace, target trace, index, target center, missing term,
    primes preventing pair transfer). No large target term is factored.
    """
    if n < 4 or n % 4:
        raise ValueError("center must be a positive multiple of four")
    for x in traces(n):
        prev = list(earlier_traces(x))
        k = len(prev) + 1
        for i, y in enumerate(prev, 1):
            if k % i:
                continue
            if y % 4 == 0:
                m, missing = y, y
            elif y % 8 == 1:
                m = (y-1)//2
                missing = m-1
            elif y % 8 == 7:
                m = (y+1)//2
                missing = m+1
            else:
                continue
            if not 4 <= m < n:
                continue
            pair = (m-1)*m*(m+1)//missing
            j = k//i
            rest, bad = j, []
            for p in range(2, j+1):
                if rest % p:
                    continue
                if pair % p == 0 and pair % (p*p):
                    bad.append(p)
                while rest % p == 0:
                    rest //= p
            yield x, y, j, m, missing, bad


if __name__ == "__main__":
    # Independent test: the two affine planes meet in at least two points.
    def plane(n):
        return n-1, n, n+1, (n-1)*n*(n+1)

    assert targets(16) == [4]
    assert degree(144, 12) == 16 and 12 not in targets(144)
    assert 12 in projective_targets(144)
    assert 288 == 2**5 * 3**2 and 289 == 17**2
    assert (577, 17, 2, 8, 7, []) in power_drops(288)
    assert 465124 == (2*341)**2 and 465125 == 5**3*61**2
    assert (930249, 9, 5, 4, 3, [5]) in power_drops(465124)
    # Entry 075. Test primitivity directly, independently of Chebyshev roots.
    for n, m in [(1124, 124), (1324, 676)]:
        assert degree(n, m) == 16
        for x in traces(n):
            for y in range(2, x):
                v = (x*x-1)*(y*y-1)
                assert isqrt(v)**2 != v
    assert 1125 == 5**3 * 3**2 and 125 == 5**3 and 124 == 4*31
    assert 1323 == 3**3 * 7**2 and 675 == 3**3 * 5**2 and 676 == 26**2
    assert all(677 % p for p in range(2, isqrt(677)+1))
    for n in range(4, 2049, 4):
        expected = [m for m in range(4, n, 4)
                    if sum(isqrt(a*b)**2 == a*b for a in plane(n) for b in plane(m)) >= 2]
        assert targets(n) == expected, (n, targets(n), expected)
        # Independent check of the root generator using all nine trace products.
        geom = [m for m in range(4, n, 4)
                if any(isqrt((x*x-1)*(y*y-1))**2 == (x*x-1)*(y*y-1)
                       for x in traces(n) for y in traces(m))]
        assert projective_targets(n) == geom
    print("Verified all 130816 pairs of distinct positive multiples of four up to 2048.")
