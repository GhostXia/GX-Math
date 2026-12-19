"""Finite extension check for the odd Pell indices in Entry 080."""
from math import isqrt, lcm

from pell_index_chain import center, trace_mod


def q(n, m):
    return center(n, m, D=2, u=1, v=1)


if __name__ == "__main__":
    j, period = 3, 60
    primes = [3, 5]
    forced = [[], []]
    for p in range(6, 2001):
        if any(p % d == 0 for d in range(2, isqrt(p)+1)):
            period = lcm(period, p)
            continue
        primes.append(p)
        hits = [i for i in (0, 1) if q(j+2*i, p) == 0]
        assert len(hits) <= 1
        if hits:
            i = hits[0]
            forced[i].append(p)
            residue = -2*i
        else:
            residue = -1
        j += period * ((residue-j)*pow(period, -1, p) % p)
        period *= p
    assert j % 30 == 3 and ((j-3)//30) % 68593 == 24593
    for n in (j, j+period):
        for p in primes:
            # Independent check using the unsplit Chebyshev trace.
            x = (trace_mod(17, (n+1)//2, p*p)-3) % (p*p)
            assert x == 0 or x % p
    print("Odd primes checked:", len(primes), "Index digits:", len(str(j)))
    print("Divisibility imposed on j and j+2:", forced)
