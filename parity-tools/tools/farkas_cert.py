"""
Offline exact-integer Farkas dual certificate generator for Parity-Lab 1218 Gate-1 controls.
Demonstrates the 'external search -> Lean kernel certificate verification' workflow:
computes exact integer dual witnesses y such that <y, A_i> <= 0 for adversaries and <y, b> > 0.
"""
from fractions import Fraction

def dot(u, v):
    return sum(a * b for a, b in zip(u, v))

def verify_farkas_int(y, rows, target):
    row_dots = [dot(y, r) for r in rows]
    t_dot = dot(y, target)
    ok = all(d <= 0 for d in row_dots) and t_dot > 0
    return ok, row_dots, t_dot

if __name__ == "__main__":
    # Feature vector (scaled to exact integers x1000 from N=30000 Gate-1 probes):
    # [L2/(N log N), SelfRefl/N, ConePhaseRatio H1^2/r2^2, HighBand IPR]
    # Target: Lambda (primes)
    b_lambda = [899, 3456, 493, 1446]
    # Adversaries: RoughEven, Twist_q3, SmallBlind
    a_rough_even = [1226, 3277, 194, 2319]
    a_twist_q3   = [510,    58, 427, 1755]
    a_small      = [127,  1220, 119, 2471]

    # Exact integer dual witness y separating Lambda from the cone of adversaries
    # (uses ConePhaseRatio + SelfRefl against L2 + HighBand IPR)
    y = [-1, 1, 10, -3]
    ok, rdots, tdot = verify_farkas_int(y, [a_rough_even, a_twist_q3, a_small], b_lambda)
    print("Farkas witness y =", y)
    print("  <y, RoughEven>  =", rdots[0])
    print("  <y, Twist_q3>   =", rdots[1])
    print("  <y, SmallBlind> =", rdots[2])
    print("  <y, Lambda>     =", tdot)
    print("  Valid Farkas certificate?", ok)
