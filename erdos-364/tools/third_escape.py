"""Check the finite bounds for h(B) in 080-escape.zh-CN.md."""
from math import gcd, isqrt


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


# The only large witness. Prove that 3 has order P-1 by Lucas's test.
P = 54428513228236769441
factors = (2, 5, 7, 13, 281, 5507, 2415703897)
rest = P - 1
assert pow(3, rest, P) == 1
for p in factors:
    assert prime(p) and rest % p == 0
    assert gcd(pow(3, (P-1)//p, P) - 1, P) == 1
    while rest % p == 0:
        rest //= p
assert rest == 1

Q = [1, 1]
while len(Q) <= 1278:
    Q.append(2*Q[-1] + Q[-2])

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
        assert (p == P or prime(p)) and x % p == 0 and x % (p*p)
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
