"""Check two implication cycles for a fixed target, without scanning summands."""

from math import gcd, prod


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
for start, vertices, a, b in [
    (+1, [307, 371, 199, 307], [89, 145, 155], [103, 59, 113]),
    (-1, [307, 293, 619, 307], [35, 61, 29], [187, 77, 155]),
]:
    assert vertices[0] == vertices[-1] == 307 and gcd(N, 307) == 1
    sign = start
    for r, s, u, v in zip(vertices[:-1], vertices[1:], a, b, strict=True):
        x, y = u * r, v * s
        assert 1 < min(u, v) <= max(u, v) <= H < min(r, s)
        assert x + y == N and gcd(x * y, 6) == 1 and mu(x) and mu(y)
        assert sign == -mu(u)  # The forbidden pair forces the other sign.
        sign = mu(v)
    delta = prod(b) - (-1)**len(a) * prod(a)
    assert sign == -start and delta != 0 and delta % N == 0
    print(f"{start:+} -> {sign:+}, determinant = {delta // N} * N")

assert 10745 + 54791 == N and mu(10745) == mu(54791) == -1
