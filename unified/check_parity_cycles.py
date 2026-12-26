"""Check two implication cycles for a fixed target, without scanning summands."""

from fractions import Fraction
from math import gcd, lcm, prod


def mu(n):
    assert n > 0
    sign, d = 1, 2
    while d * d <= n:
        if n % d == 0:
            n //= d
            if n % d == 0:
                return 0
            sign = -sign
        d += 1
    return sign if n == 1 else -sign


N, H = 65536, 187
assert 2 * H < N and H**2 < N
# Use one slope per vertex, including the common root of both paths.
slopes = {307: 0, 371: 1, 199: -1, 293: 1, 619: -1}
offsets = set(slopes.values())
for start, vertices, left, right in [
    (+1, [307, 371, 199, 307], [89, 145, 155], [103, 59, 113]),
    (-1, [307, 293, 619, 307], [35, 61, 29], [187, 77, 155]),
]:
    assert vertices[0] == vertices[-1] == 307 and gcd(N, 307) == 1
    sign = start
    for r, s, u, v in zip(vertices[:-1], vertices[1:], left, right, strict=True):
        x, y = u * r, v * s
        assert 1 < min(u, v) <= max(u, v) <= H < min(r, s)
        assert x + y == N and gcd(x * y, 6) == 1 and mu(x) and mu(y)
        assert sign == -mu(u)  # The forbidden pair forces the other sign.
        sign = mu(v)

        # Match both nonconstant coefficients of N*(P^2 + 4*h^2).
        i, j = slopes[r], slopes[s]
        a = Fraction(4*N + j*(x*i + y*j), x*(i-j))
        b = Fraction(4*N + i*(x*i + y*j), y*(j-i))
        assert x*(i+a) + y*(j+b) == 0 and x*i*a + y*j*b == 4*N
        assert len({i, j, a, b}) == 4 and gcd(x, y) == 1
        offsets.update((a, b))
    delta = prod(right) - (-1)**len(left) * prod(left)
    assert sign == -start and delta != 0 and delta % N == 0
    print(f"{start:+} -> {sign:+}, determinant = {delta // N} * N")

assert 10745 + 54791 == N and mu(10745) == mu(54791) == -1
L = lcm(*(q.denominator for q in offsets))
M = max(abs(int(L*q)) for q in offsets)
assert 101*H < 99*min(slopes) and (101*H)**2 < 100**2*N
print(f"{len(offsets)} slopes, L = {L}, max integral offset = {M}")
