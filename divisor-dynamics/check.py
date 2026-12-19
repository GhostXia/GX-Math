"""Exact certificates for the examples, without expanding the growing orbits."""
from math import gcd, isqrt, lcm, prod


def denominator(n):
    return prod(d+1 for d in range(1, 2*n+1) if 2*n % d == 0
                and all((d+1) % k for k in range(2, isqrt(d+1)+1)))


def value(n, a):
    return a**(2*n+1) - a


def pair_output(n):
    g = gcd(value(n, 2), value(n, 22))
    # All gcds in this example are supported on the primes of 1806.
    d = 1
    for p in (2, 3, 7, 43):
        if g % p == 0:
            d *= p
            while g % p == 0:
                g //= p
    assert g == 1 and d % 2 == 0
    return d // 2


if __name__ == "__main__":
    assert denominator(4) == 30 and denominator(136) == 69870
    assert value(4, 2) % 17 == 0 and value(136, 2) % 289 == 0
    for p in (3, 5, 7, 11, 13, 17):
        order = next(d for d in range(1, p) if pow(4, d, p) == 1)
        assert order == (4 if p == 17 else (p-1)//2)
    assert gcd(value(136, 2), value(136, 22)) == 17 * denominator(136)
    assert gcd(value(3, 2), value(3, 22)) == 3 * denominator(3)
    assert denominator(903) == 1806
    assert pair_output(7) == 129 and denominator(7) // 2 == 3
    seeds = (1, 3, 7, 21, 43, 129, 301, 903)
    for n in seeds:
        assert 903 % n == 0
        for _ in range(3):
            n = lcm(n, pair_output(n))
        assert n == 903
    assert [lcm(n, pair_output(n)) for n in (1, 3, 21, 903)] == [3, 21, 903, 903]
    print("Verified the 17-adic obstruction and all eight seeds of 903.")
