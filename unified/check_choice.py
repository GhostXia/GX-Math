"""Finite checks for the fixed-query examples in Bridges.zh-CN.md."""
from fractions import Fraction
from itertools import combinations, product


def subsets(s):
    return [frozenset(u) for n in range(len(s) + 1) for u in combinations(s, n)]


# Includes empty successes, a single realized fiber, and menus with many winners.
ports = frozenset(range(3))
families = subsets(ports)
for success in product(families, repeat=3):
    def common(worlds):
        return ports.intersection(*(success[w] for w in worlds))

    bad = [u for u in families if not common(u)]
    minimal = [u for u in bad if not any(v < u for v in bad)]
    for obs in product(range(2), repeat=3):
        ok = all(common(w for w in ports if obs[w] == y) for y in set(obs))
        assert ok == all(len({obs[w] for w in u}) > 1 for u in minimal)
print("4096 three-port designs verified")

# Every two radius-one balls intersect, but all four have no common center.
cube = list(product(range(2), repeat=3))
balls = [{y for y in cube if sum(a != b for a, b in zip(x, y)) <= 1}
         for x in cube if sum(x) % 2 == 0]
assert all(a & b for a, b in combinations(balls, 2)) and not set.intersection(*balls)

# Union-closed families. Query whether some nonempty member lies in a half.
ground = frozenset(range(4))
codes = set()
for j in ground:
    family = [frozenset(), frozenset([j]), ground]
    assert all(a | b in family for a in family for b in family)
    assert {x for x in ground if 2 * sum(x in s for s in family) >= len(family)} == {j}
    codes.add(tuple(any(s and s <= half for s in family) for half in ({1, 3}, {2, 3})))
assert len(codes) == 4

# Two moving runners. A feasible intersection contains a left endpoint.
times = {Fraction(3*k + 1, 3*v) for v in (1, 2, 3) for k in range(v)}
def feasible(v):
    return {t for t in times if all(1 <= 3 * ((t*u) % 1) <= 2 for u in (1, v))}

assert feasible(2) == {Fraction(1, 3), Fraction(2, 3)}
assert Fraction(4, 9) in feasible(3) and not feasible(2) & feasible(3)

# A unit equilateral triangle. Pin vertex 0 to color 0 by symmetry.
edges = set(combinations(ports, 2))
for colors in (2, 3):
    menus = [{e for e in edges if c[e[0]] != c[e[1]]}
             for c in product(range(colors), repeat=3) if c[0] == 0]
    assert all(any(u <= m for m in menus) == (colors == 3 or u != edges)
               for u in subsets(edges))
print("noise, union-closed families, runner times and triangle verified")
