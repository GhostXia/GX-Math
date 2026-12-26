"""Check three fixed-target certificates without scanning summands."""

from fractions import Fraction
from math import gcd, lcm, prod


def factors(n):
    assert n > 0
    primes, d = [], 2
    while d * d <= n:
        while n % d == 0:
            primes.append(d)
            n //= d
        d += 1
    if n > 1:
        primes.append(n)
    return primes


def mu(n):
    fs = factors(n)
    return (-1)**len(fs) if len(fs) == len(set(fs)) else 0


N, H = 65536, 187


def path(target, root, start, vertices, left, right):
    assert 2 * H < target and H**2 < target and gcd(target, root) == 1
    assert vertices[0] == vertices[-1] == root
    sign = start
    for r, s, u, v in zip(vertices[:-1], vertices[1:], left, right, strict=True):
        x, y = u * r, v * s
        assert 1 < min(r, s) and 1 < min(u, v) <= max(u, v) <= H
        assert x + y == target and gcd(x, y) == gcd(x*y, 6) == 1 and mu(x) and mu(y)
        assert sign == -mu(u)  # The forbidden pair forces the other sign.
        sign = mu(v)
        yield r, s, x, y
    delta = prod(right) - (-1)**len(left) * prod(left)
    assert sign == -start and delta != 0 and delta % target == 0
    print(f"N={target}, root={root}, {start:+} -> {sign:+}, determinant = {delta // target} * N")


def negatives(rows):
    return [(x, y) for _, _, x, y in rows if mu(x) == mu(y) == -1]


immediate = [
    *path(N, 307, +1, [307, 371, 199, 307], [89, 145, 155], [103, 59, 113]),
    *path(N, 307, -1, [307, 293, 619, 307], [35, 61, 29], [187, 77, 155]),
]
assert negatives(immediate) == [(10745, 54791)]
assert [p for p in factors(54791) if factors(N-p) == [N-p]] == [17]

# Use one slope per vertex, matching both nonconstant coefficients of N*(P^2 + 4*h^2).
slopes = {307: 0, 371: 1, 199: -1, 293: 1, 619: -1}
offsets = set(slopes.values())
for r, s, x, y in immediate:
    assert H < min(r, s)
    i, j = slopes[r], slopes[s]
    a = Fraction(4*N + j*(x*i + y*j), x*(i-j))
    b = Fraction(4*N + i*(x*i + y*j), y*(j-i))
    assert x*(i+a) + y*(j+b) == 0 and x*i*a + y*j*b == 4*N
    assert len({i, j, a, b}) == 4
    offsets.update((a, b))
L = lcm(*(q.denominator for q in offsets))
M = max(abs(int(L*q)) for q in offsets)
assert 101*H < 99*min(slopes) and (101*H)**2 < 100**2*N
print(f"{len(offsets)} slopes, L = {L}, max integral offset = {M}")

delayed = [
    *path(N, 269, +1, [269, 581, 521, 269], [73, 85, 85], [79, 31, 79]),
    *path(N, 269, -1, [269, 601, 257, 373, 367, 601, 269],
          [85, 65, 91, 35, 23, 71], [71, 103, 113, 143, 95, 85]),
]
assert negatives(delayed) == [(13055, 52481)]
assert all(len(factors(N-p)) > 1 for p in factors(13055) + factors(52481))
sources = factors(52481)[::-1]
for t, flux in enumerate([4, 4, 5, 6, 5, 4, 7, 3, 6, 2]):
    complements = [factors(N-p) for p in sources]
    assert sum(q*q <= N for fs in complements for q in set(fs)) == flux
    hits = [p for p, fs in zip(sources, complements) if len(fs) == 1]
    assert hits == {8: [5039], 9: [60497]}.get(t, [])
    assert hits == [p for p, fs in zip(sources, complements) if 3*max(p, fs[-1]) > N]
    sources = [fs[-1] for fs in complements]

target = 47156
trapped = [
    *path(target, 263, +1, [263, 407, 127, 263], [23, 65, 187], [101, 163, 89]),
    *path(target, 263, -1, [263, 1307, 83, 263], [65, 35, 77], [23, 17, 155]),
]
assert negatives(trapped) == [(6391, 40765)]
cycle = [29, 683, 2213, 211, 229, 281, 5, 31]
assert factors(40765) == [5, 31, 263] and factors(target-263) == [3, 7, 7, 11, 29]
assert [factors(target-p)[-1] for p in cycle] == cycle[1:] + cycle[:1]
assert 3*max(263, *cycle) <= target and factors(target-7) == [47149]
print("Verified immediate hit, delayed hit, closed eight-cycle and alternate edge.")
