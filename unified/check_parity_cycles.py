"""Verify fixed sign paths and branch certificates without scanning summands."""

from fractions import Fraction
from math import gcd, isqrt, lcm, prod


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


def select_exit(complement, vertex_product):
    """Return the least prime divisor outside a supplied set of primes, if any."""
    assert complement > 0 and vertex_product > 0
    while (d := gcd(complement, vertex_product)) > 1:
        complement //= d
    if complement == 1:
        return None
    return next((d for d in range(2, isqrt(complement)+1) if complement % d == 0), complement)


N, H = 65536, 187
assert 2 * H < 47156 < N and H**2 < 47156


def path(target, root, start, vertices, left, right, *, bounds=(2, H), wheel=6):
    assert gcd(target, root) == 1
    assert vertices[0] == vertices[-1] == root
    sign = start
    for r, s, u, v in zip(vertices[:-1], vertices[1:], left, right, strict=True):
        x, y = u * r, v * s
        assert 1 < min(r, s) and bounds[0] <= min(u, v) <= max(u, v) <= bounds[1]
        assert x + y == target and gcd(x, y) == gcd(x*y, wheel) == 1 and mu(x) and mu(y)
        assert sign == -mu(u)  # The forbidden pair forces the other sign.
        sign = mu(v)
        yield r, s, x, y
    delta = prod(right) - (-1)**len(left) * prod(left)
    assert sign == -start and delta != 0 and delta % target == 0
    print(f"N={target}, root={root}, {start:+} -> {sign:+}, determinant = {delta // target} * N")


def negatives(rows):
    return [(x, y) for _, _, x, y in rows if mu(x) == mu(y) == -1]


def splice(target, r, t, a, b, pivot, cap, budget):
    """Try a bounded number of odd solutions per side of a squarefree negative row."""
    assert target == a*r + b*t and mu(a*r) == mu(b*t) == -1
    assert target % 2 == 0 and pivot > 1 and pivot % 2 == 1 and budget > 0
    step = 2*pivot
    if gcd(r*t, step) != 1:
        return None

    def legs(base, old, direction):
        # base*u + pivot*v = target with v odd, 1 <= u,v <= cap.
        residue = (target-pivot)*pow(base, -1, step) % step
        lo = max(1, (target-cap*pivot+base-1)//base)
        hi = min(cap, (target-pivot)//base)
        u = lo+(residue-lo) % step if direction > 0 else hi-(hi-residue) % step
        for _ in range(budget):
            if not lo <= u <= hi:
                break
            v = (target-base*u)//pivot
            if (mu(u) == mu(old) and mu(base*u) and mu(pivot*v)
                    and gcd(base*u, pivot*v) == 1):
                yield u, v
            u += direction*step

    right = {mu(d): (d, c) for c, d in legs(t, b, 1)}
    for u, v in legs(r, a, -1):
        if -mu(v) in right:
            return u, v, *right[-mu(v)]
    return None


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

# Wait for the first multiple of 3, take 3 once and resume default iteration.
for start in [263, *cycle]:
    p = start
    for delay in range(3):
        if (target-p) % 3 == 0:
            break
        p = factors(target-p)[-1]
    assert (target-p) % 3 == 0 and factors(target-p)[-1] != 3
    assert delay <= (1 if start in factors(40765) else 2)
tail = [3, 773, 15461, 2113, 1453, 6529, 40627]
assert [factors(target-p)[-1] for p in tail[:-1]] == tail[1:]
assert tail[-2] + tail[-1] == target and factors(target-tail[-2]) == [tail[-1]]

# The gcd rule can leave immediately from each of the nine vertices.
region = [263, *cycle]
product = prod(region)
for start in region:
    p = select_exit(target-start, product)
    assert p == min(set(factors(target-start)) - set(region))
    for _ in range(6):
        assert p not in region
        q = factors(target-p)[-1]
        if p + q == target:
            break
        p = q
    else:
        raise AssertionError(f"no hit from {start} within the certified tail")

# A lower bound on switches from 3 at N=94. All unspecified heights are zero.
height = {3: 2, 13: 2, 7: 1, 29: 1}
for p, h in height.items():
    fs = factors(94-p)
    assert len(fs) > 1 and all(h <= height.get(q, 0) + (q != fs[-1]) for q in fs)
assert [factors(94-p) for p in [3, 13, 7, 29, 5]] == [[7, 13], [3]*4, [3, 29], [5, 13], [89]]
seen = {3, 13}
for p, q in [(3, 7), (7, 29), (29, 5)]:
    assert select_exit(94-p, prod(seen)) == q
    seen.add(q)
assert select_exit(94-13, 3*13) is None
print("Verified the one-switch rule at 47156 and the sharp two-switch bound at 94.")


def check_closed(n, vertices, seeds):
    assert seeds <= vertices
    product = prod(vertices)
    for p in vertices:
        assert factors(p) == [p] and 3 <= p <= n-3 and gcd(n, p) == 1
        fs = factors(n-p)
        assert len(fs) >= 2 and set(fs) <= vertices
        assert select_exit(n-p, product) is None


# Bożek, arXiv:1909.09900, figures 7(b) and 4. Every outgoing edge is checked.
back6142 = ([15, 13, 15], [133, 79], [319, 341])
rows6142 = [
    *path(6142, 15, +1, [15, 7, 15], [283, 1], [271, 409], bounds=(1, 409), wheel=2),
    *path(6142, 15, -1, *back6142, bounds=(1, 409), wheel=2),
]
assert negatives(rows6142) == [(7, 6135)] and factors(6135) == [3, 5, 409]
closed6142 = {3, 5, 7, 13, 17, 19, 157, 227, 409, 877}
check_closed(6142, closed6142, {7, *factors(6135)})
assert all(len(set(factors(6142-p))) >= 2 for p in closed6142)
assert [factors(6142-p)[-1] for p in (13, 227, 5, 19, 157)] == [227, 13, 19, 157, 19]
assert 5 in factors(6142-227) and factors(6142-11) == [6131]

# Same root and backward path, different forward path. Reseeding is external.
alternate = [
    *path(6142, 15, +1, [15, 23, 15], [43, 119], [239, 227], bounds=(2, 409), wheel=2),
    *rows6142[2:],
]
assert negatives(alternate) == [(2737, 3405)]
assert factors(3405) == [3, 5, 227] and set(factors(3405)) <= closed6142
seed = select_exit(2737, prod(closed6142))
assert seed == 23 and factors(2737) == [7, 17, 23]
branch = select_exit(6142-seed, prod(closed6142))
assert branch == 29 and factors(6142-seed) == [29, 211] and factors(6142-branch) == [6113]
assert factors(6142-211) == [3, 3, 659] and factors(6142-659) == [5483]

# Generate the replacement before testing the new seed's complement.
pivot = select_exit(gcd(*back6142[2]), prod(closed6142))
r, t, x, y = rows6142[1]
assert splice(6142, r, t, x//r, y//t, pivot, 409, 4) is None
u, v, d, c = splice(6142, r, t, x//r, y//t, pivot, 409, 5)
repaired = [
    *path(6142, 15, +1, [15, r, pivot, t], [283, u, d], [271, v, c],
          bounds=(2, 409), wheel=2),
    *rows6142[2:],
]
assert repaired[0] == rows6142[0] and negatives(repaired) == [(3157, 2985)]
assert pivot in factors(3157) and pivot not in closed6142 and factors(6142-pivot) == [6131]
print(f"Replaced one edge through {pivot} with coefficients {(u, v, d, c)}.")

# Only the small-prime cover and the eight vertices need checking for the obstruction.
core128 = {3, 5, 7, 11, 13, 23, 29, 41}
check_closed(128, core128, {q for q in range(3, (128-2)//9+1) if factors(q) == [q]})
assert 53 not in core128 and set(factors(128-53)) <= core128
assert factors(128-19) == [109]

# The larger summand in every row is 3-rough. Some smaller summands contain 3.
rows1718 = [
    *path(1718, 11, +1, [11, 23, 5, 31, 11], [83, 71, 77, 21], [35, 17, 43, 97],
          bounds=(1, 97), wheel=2),
    *path(1718, 11, -1, [11, 31, 13, 11], [35, 55, 89], [43, 1, 51],
          bounds=(1, 97), wheel=2),
]
assert all(gcd(max(x, y), 6) == 1 for _, _, x, y in rows1718)
assert negatives(rows1718) == [(1705, 13)] and factors(1705) == [5, 11, 31]
check_closed(1718, {3, 5, 7, 11, 13, 17, 29, 31, 37, 41, 43, 53, 59, 67, 79, 89, 127,
                    137, 149, 181, 211, 239, 241, 383, 523, 563, 569, 571}, {13, *factors(1705)})
print("Verified full closure at 6142 and 1718, and reseeding at 6142 via 23 -> 29.")
