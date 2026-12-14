"""Numerical checks behind entry 015 (the negative Pell descent leaf).

Part A re-derives, for small discriminants, the data quoted in ProofMesh notes
5723 and 5724 on the node ``negative_pell_cubic_descent`` of task ``L-erdos-p364``.

Part B checks the positive Pell analogue of the coprimality statement, which is
false: for D = 209991 = 3 * 69997 (squarefree, D = 7 mod 8) the fundamental
solution of x^2 - D*y^2 = 1 has D dividing its second coordinate.

Pure Python, no dependencies.  Run:  python negative_pell_checks.py
"""
import math


def factor(n):
    f, d, t = {}, 2, n
    while d * d <= t:
        while t % d == 0:
            f[d] = f.get(d, 0) + 1
            t //= d
        d += 1
    if t > 1:
        f[t] = f.get(t, 0) + 1
    return f


def is_squarefree(n):
    return all(e == 1 for e in factor(n).values())


def all_primes_1_mod_4(n):
    return all(p % 4 == 1 for p in factor(n))


def cf_fundamental(N):
    """Fundamental solutions of x^2 - N*y^2 = -1 and of x^2 - N*y^2 = 1.

    Returns ``(neg, pos)`` where each entry is a pair or ``None`` when the
    corresponding equation has no solution.  Continued fractions are used with
    the convention that an odd period length gives the negative Pell solution
    at the convergent preceding the end of the period.
    """
    a0 = math.isqrt(N)
    if a0 * a0 == N:
        return (None, None)
    m, d, a = 0, 1, a0
    p_prev, p = 1, a0
    q_prev, q = 0, 1
    period = 0
    while True:
        m = d * a - m
        d = (N - m * m) // d
        a = (a0 + m) // d
        p_prev, p = p, a * p + p_prev
        q_prev, q = q, a * q + q_prev
        period += 1
        if a == 2 * a0:
            break
        if period > 200000:
            return ("CAP", "CAP")
    if period % 2 == 1:
        return ((p_prev, q_prev), None)
    return (None, (p_prev, q_prev))


def power(eps, n, D):
    """eps**n in Z[sqrt D]."""
    x, y = 1, 0
    for _ in range(n):
        x, y = eps[0] * x + D * eps[1] * y, eps[1] * x + eps[0] * y
    return (x, y)


def part_a(limit=300):
    print("Part A: negative Pell discriminants, D at most", limit)
    rows = []
    for D in range(5, limit + 1):
        if not is_squarefree(D) or D % 2 == 0 or not all_primes_1_mod_4(D):
            continue
        neg, _ = cf_fundamental(D)
        if neg is None or neg == "CAP":
            continue
        rows.append((D,) + neg)
    print("  solvable discriminants:", len(rows))

    divides = 0
    jstar_bad = 0
    gcd_bad = 0
    prev_bad = 0
    for D, x0, y0 in rows:
        if y0 % D == 0:
            divides += 1
            print("  !! D divides y0 at D =", D)
        jstar = D // math.gcd(D, y0)
        eps = (x0, y0)
        neg3, _ = cf_fundamental(D ** 3)
        if neg3 == "CAP":
            continue
        solvable = neg3 is not None
        if (jstar % 2 == 1) != solvable:
            jstar_bad += 1
            print("  !! j* parity mismatch at D =", D)
        if solvable and jstar % 2 == 1:
            X, Y = power(eps, jstar, D)
            if Y % D != 0 or (X, Y // D) != neg3:
                jstar_bad += 1
                print("  !! j* solution mismatch at D =", D)
        if solvable:
            x1, y1 = neg3
            if math.gcd(D, y1) != 1:
                gcd_bad += 1
            if math.gcd(D ** 3, D * y1) != D:
                prev_bad += 1

    print("  cases with D dividing y0            :", divides)
    print("  violations of the j* formula        :", jstar_bad)
    print("  cases with gcd(D, y1) != 1          :", gcd_bad)
    print("  cases with gcd(D^3, D*y1) != D      :", prev_bad)
    print("  sample rows:")
    for D, x0, y0 in rows[:8]:
        neg3, _ = cf_fundamental(D ** 3)
        if neg3 in (None, "CAP"):
            print(f"    D={D:<5} (x0,y0)=({x0},{y0})  D^3 equation not solved here")
            continue
        x1, y1 = neg3
        print(f"    D={D:<5} (x0,y0)=({x0},{y0})  j*={D // math.gcd(D, y0)}  "
              f"gcd(D,y1)={math.gcd(D, y1)}  gcd(D^3,D*y1)={math.gcd(D ** 3, D * y1)}")


def part_b():
    print()
    print("Part B: the positive Pell analogue is false")
    D = 209991
    print("  D =", D, "= 3 * 69997, squarefree:", is_squarefree(D), " D mod 8 =", D % 8)
    _, pos = cf_fundamental(D)
    x1, y1 = pos
    print("  fundamental solution of x^2 - D*y^2 = 1:")
    print("    x1 =", x1)
    print("    y1 =", y1)
    print("  norm check x1^2 - D*y1^2 =", x1 * x1 - D * y1 * y1)
    print("  D divides y1:", y1 % D == 0)
    print("  y1 / D =", y1 // D if y1 % D == 0 else None)


if __name__ == "__main__":
    part_a()
    part_b()
