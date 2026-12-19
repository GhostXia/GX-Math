"""Check the finite bounds for h(B) in 080-escape.zh-CN.md."""
from math import gcd, isqrt

from pell_index_chain import center

# Complete factorizations of q-1, with a generator modulo q.
P = 54428513228236769441
lucas = {
    P: (3, [2, 5, 7, 13, 281, 5507, 2415703897]),
    489133282872437279: (13, [2, 47, 97, 577, 13729, 6771937]),
    19175002942688032928599: (3, [2, 3, 11, 19, 59, 601, 2281, 63018038201]),
    63018038201: (6, [2, 5, 13, 29, 239, 269]),
    419297406756778731194526681071: (7, [2, 5, 7, 73, 107, 116565523, 6578810577366917]),
    6578810577366917: (2, [2, 7, 191, 1230144087017]),
    1230144087017: (3, [2, 13, 149, 79384621]),
    17012811156608247631227391967: (5, [2, 127, 229, 3691, 8923, 8880797025652757]),
    8880797025652757: (2, [2, 179, 343529, 36105679]),
    123426017006182806728593424683999798008235734137469123231828679:
        (3, [2, 3, 7, 163, 199, 487, 32887, 47791, 7761799, 610924681, 3493720040136817, 7144621758971]),
    3493720040136817: (11, [2, 3, 7, 19, 29, 41, 59, 239, 4663]),
    7144621758971: (2, [2, 5, 4967, 143841791]),
}


def prime(p):
    if p not in lucas:
        assert p < 10**10, f"missing primality certificate for {p}"
        return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))
    a, factors = lucas[p]
    rest = p - 1
    assert pow(a, rest, p) == 1
    for d in factors:
        assert 1 < d < p and rest % d == 0 and prime(d)
        assert gcd(pow(a, (p-1)//d, p) - 1, p) == 1
        while rest % d == 0:
            rest //= d
    return rest == 1


Q = [1, 1]
while len(Q) <= 1278:
    Q.append(2*Q[-1] + Q[-2])

# One simple witness for every class-three prime through 226.
witnesses = {
    3: 7, 7: 239, 11: 23, 19: 9369319, 23: 47, 31: 865087, 43: 153511,
    47: Q[47], 59: Q[59], 67: 681400319, 71: 1279, 79: 2939707079,
    83: 167, 103: 1031, 107: 419297406756778731194526681071,
    127: 17012811156608247631227391967, 131: 263, 139: 72559, 151: 2719,
    163: Q[163], 167: 108732031, 179: 359, 191: 383, 199: 216911,
    211: 2111, 223: 7583,
}
assert set(witnesses) == {p for p in range(3, 227, 4) if prime(p)}
for p, q in witnesses.items():
    assert prime(q) and q % 4 == 3 and Q[p] % q == 0 and Q[p] % (q*q)
print("Class-three prime indices below 227 covered:", len(witnesses))

# The least possible q can occur twice, even at prime rank.
p, q = 773231, 1546463
assert prime(p) and prime(q) and q == 2*p+1 and p % 4 == q % 4 == 3
x = center(p, q**3, D=2, u=1)
assert x and x % (q*q) == 0
print("Repeated witness at", p, "Q mod q^3 =", x)

# Transfer a gap in the reduced residues modulo 13# to a Pell index.
p, a, M, G = 859, 9439, 30030, 21
assert prime(p) and p % 4 == 3 and p*a % M == 1
assert all(gcd(a+k, M) > 1 for k in range(1, G+1))
assert all(Q[p] % d for d in range(2, (G+1)*p + 1))

# A path in the 3 mod 4 subgraph from section 5.
for p, q in ((3, 7), (7, 239), (239, 479)):
    assert prime(p) and prime(q) and p % 4 == q % 4 == 3
    assert Q[p] % q == 0 and Q[p] % (q*q) != 0

# Sieve the small witnesses. The five exceptions are checked separately.
limit = 424577
sieve = bytearray([1]) * (limit + 1)
for p in range(2, isqrt(limit) + 1):
    if sieve[p]:
        sieve[p*p::p] = bytes((limit-p*p)//p + 1)
small = [p for p in range(3, limit+1, 2) if sieve[p]]
extra = {281: P, 569: 126612743, 839: 63018038201, 881: 1471271, 1049: 496073}
records = []
bound = 0
for j in range(3, 1277, 2):
    x = Q[j]*Q[j+2]
    witness = next((p for p in small if x % p == 0 and x % (p*p)), None)
    if witness is None:
        p = extra[j]
        assert prime(p) and x % p == 0 and x % (p*p)
    elif witness > bound:
        bound = witness
        records.append((j, bound))
assert records == [(3, 7), (5, 41), (17, 103), (19, 239), (29, 424577)]

# For a prime index n, every prime divisor is 1 mod 2n and ±1 mod 8.
for n in (281, 283):
    assert prime(n)
    assert all(Q[n] % d for d in range(2*n+1, 10**9+1, 2*n) if d % 8 in (1, 7))
print("First failures (j, prime):", records)
print("h(424577) = h(10^9) = 281")
print(f"h({P}) >= 1277")
