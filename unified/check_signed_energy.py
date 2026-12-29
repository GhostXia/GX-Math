"""Verify Round 3 (D -> E) signed energy separation, strict Cauchy-Schwarz boundary,
global-to-local leakage bounds, D->E->C conflict elimination, and ProofMesh-inspired models."""
from itertools import product


def inner(v, u):
    return sum(a * b for a, b in zip(v, u))


def norm_sq(u):
    return sum(a * a for a in u)


def check_dual_error_separation():
    # Public zero-mean contrast vector v kills every constant kernel drift G = [c, c, c, c]
    v = (1, 1, -1, -1)
    assert sum(v) == 0
    nv = norm_sq(v)
    assert nv == 4

    tested = 0
    strict_pass = 0
    for z in product((-2, -1, 0, 1, 2), repeat=4):
        for l in product((-1, 0, 1), repeat=4):
            g = (100, 100, 100, 100)
            y = tuple(zi + gi + li for zi, gi, li in zip(z, g, l))
            assert inner(v, g) == 0
            E = norm_sq(l)
            m = 1
            iy = inner(v, y)
            if iy > m and nv * E < (iy - m) ** 2:
                assert inner(v, z) > m
                strict_pass += 1
            tested += 1

    # Positive witness matching SignedEnergyExamples.pos_dual_error_example
    z_pos = (1, 0, -1, 0)
    g = (100, 100, 100, 100)
    l_pos = (1, 0, 0, -1)
    y_pos = tuple(zi + gi + li for zi, gi, li in zip(z_pos, g, l_pos))
    assert inner(v, g) == 0 and norm_sq(l_pos) == 2 and inner(v, y_pos) == 4
    assert nv * 2 < (4 - 1) ** 2 and inner(v, z_pos) == 2 > 1

    # Negative equal-energy opposite-direction boundary witness
    z_neg = (1, 0, 0, 0)
    l_opp = v  # -(-1) * v
    y_neg = tuple(zi + gi + li for zi, gi, li in zip(z_neg, g, l_opp))
    assert norm_sq(l_opp) == 4 and inner(v, y_neg) == 5
    assert nv * norm_sq(l_opp) == (inner(v, y_neg) - 1) ** 2 == 16
    assert inner(v, z_neg) == 1  # strict `<` fails at boundary equality!
    print(f"Verified {tested} dual-error separation trials ({strict_pass} strict margins) + boundary sharpness.")


def check_part_e_and_dec():
    # Global positive, local zero
    w = [0, 0, 5, 5]
    assert sum(w) == 10 > 0 and sum(w[:2]) == 0 and not any(x > 0 for x in w[:2])

    # Short-box period-3 zero-mean leakage channel
    def per3(n):
        r = n % 3
        return 1 if r == 0 else (-1 if r == 1 else 0)

    for n0 in range(10):
        assert sum(per3(n0 + i) for i in range(3)) == 0
    box_sum = sum(per3(i) for i in range(7))
    assert abs(box_sum) <= 1 * (7 % 3) == 1

    # End-to-end D -> E -> C two-world conflict elimination
    v = (1, 1, -1, -1)
    z_true, z_false = (1, 0, -1, 0), (0, 0, 0, 0)
    bit_true = inner(v, z_true) > 1
    bit_false = inner(v, z_false) > 1
    assert bit_true is True and bit_false is False
    assert any(v[i] * z_true[i] > 0 for i in (0, 2))
    print("Verified global-pos/local-zero counterexample, period-3 leakage bound, and D->E->C chain.")


def check_proofmesh_models():
    # p583 signed pricing violation
    demand = [1, 1]
    paid = [1, 0]
    assert sum(paid) < sum(demand)
    assert any(d - p > 0 for d, p in zip(demand, paid))

    # p375 divisor bucket witness
    non_overflow = [1, 1, 1, 0]  # primes [2, 3, 5, 7]
    b_overflow = 1
    assert sum(non_overflow) + b_overflow >= 4 and b_overflow <= 1
    assert any(x > 0 for x in non_overflow)
    print("Verified non-arithmetic p583 signed-pricing and p375 divisor-bucket models.")


if __name__ == "__main__":
    check_dual_error_separation()
    check_part_e_and_dec()
    check_proofmesh_models()
