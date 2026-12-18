"""Check the forced factors in Entries 076–077 in Z[sqrt(63)] modulo p²."""
from math import isqrt


def trace_mod(a, k, m):
    """T_k(a) mod m by doubling, independent of quadratic-ring powering."""
    x, y = 1, a % m
    for bit in bin(k)[2:]:
        mid = (2*x*y - a) % m
        if bit == "0":
            x, y = (2*x*x - 1) % m, mid
        else:
            x, y = mid, (2*y*y - 1) % m
    return x


def center(k, modulus, *, D=63, u=8, v=1):
    """Real coefficient of (u + v√D)^k modulo modulus."""
    a, b = 1, 0
    while k:
        if k % 2:
            a, b = (a*u + D*b*v) % modulus, (a*v + b*u) % modulus
        u, v = (u*u + D*v*v) % modulus, (2*u*v) % modulus
        k //= 2
    return a


def forced_branches():
    """Each row tests only a known divisor d of a hypothetical success index."""
    branches = {
        1: (7,),
        7: (29, 197, 2857),
        29: (233,),
        197: (4729, 27581, 148933, 175723),
        203: (2437, 2017009),
        2857: (3074131,),
        233: (7457, 32621, 34483, 41941, 285191),
        2437: (536141,),
        148933: (56594539,),
        175723: (702893, 137766833),
        7457: (1252777,),
        32621: (260969, 391451),
        41941: (1342111,),
        285191: (126624803,),
        260969: (315250553,),
        391451: (7829021, 18789649),
        1342111: (107368879,),
        107368879: (429475517,),
    }
    required, count = 1, 0
    for d, primes in branches.items():
        assert required % d == 0
        for p in primes:
            assert required % p and p > 1 and all(p % t for t in range(2, isqrt(p)+1))
            x = center(d, p*p)
            assert trace_mod(8, d, p*p) == x
            f = x*(x*x-1)
            assert f % p == 0 and f % (p*p) != 0
            # Check that the branch also works at the entire running index.
            y = trace_mod(8, required, p*p)
            assert y*(y*y-1) % p == 0 and y*(y*y-1) % (p*p) != 0
            required *= p
            count += 1
    return required, count


if __name__ == "__main__":
    r = 1
    for p in (7, 29, 197, 233, 2437, 2857, 4729, 7457, 27581):
        assert p > 1 and all(p % d for d in range(2, isqrt(p) + 1))
        x = center(r, p*p)
        product = x*(x*x - 1)
        assert product % p == 0 and product % (p*p) != 0
        print(r, p, x)
        r *= p
    assert r == 63099718248586895676354911
    print("Required divisor:", r)
    required, count = forced_branches()
    assert count == 31 and required % r == 0
    print("Distinct forced primes:", count, "Full divisor:", required)
    # One finite CRT example. The seed here is deliberately different from 8.
    a = 6764855627332061754526875590002340848
    assert a % 4 == 0 and a % 49 == 8
    r = 7
    for p in (29, 233, 2797, 44753, 537037):
        assert all(p % t for t in range(2, isqrt(p)+1))
        x = trace_mod(a, r, p*p)
        assert x % p == 0 and x != 0
        r *= p
