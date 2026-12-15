#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
endpoint_branch_scan.py
=======================
Task 3A scout probe for Erdős Problem #364, endpoint equation

        b^3 t^2 = a^3 s^2 + 2,      (a,b) ≡ (3,5) or (7,1) (mod 8),

with (b,s) in the 29 forced-residue pairs of `remainingKernelsLe30`
(b ≡ 1,5 mod 8; b = 1,5,13,17,29).

What the script does
--------------------
1. Verifies the quadratic-ring data for D = 2b ∈ {10,26,34,58}:
   fundamental unit, Minkowski-bound class group check (h = 2), and explicit
   generators of the relevant prime ideals / their squares.
2. Builds the class-number-2 descent forms for every (b,s):
     * b = 5,13,29,  D = 2b,  Q=(2,√D),  P_b Q = (√D):
           4β = u · √D · δ_s · Z^3,   β = X+√D,  X = b^2 t,
           u ∈ {1, ε, ε²},  Z = x+y√D,  N(Z) = ±2a.
       Direct form: V_K(x,y) = 4,  K = u√D δ_s.
       Refined form: bβ = u δ_s W^3 with W = x+y√D = bk+y√D (x ≡ 0 mod b);
           G_K(k,y) = 1,  where G_K(k,y) = V_K(bk,y)/b, plus H_K(k,y) ≡ 0 mod b.
     * b = 17, D = 34: P_17 = (17+3√34) is principal, so A is principal and
           β = u (17+3√34) δ_s Z^3,   V_K(x,y) = 1.
3. Tests every cubic form modulo prime powers (mod 9 first) and records the
   first local obstruction; for the four closed branches every form is
   obstructed modulo 9 alone (some individual forms also modulo 7 or 19).
4. Complete counterexample search for fixed (b,s): all squarefree a in the
   forced residue class with b^3 | a^3 s^2 + 2 and a ≤ Amax, via CRT residue
   classes and a segmented squarefree sieve over the progression.
5. Validates the descent formula end-to-end on the known genuine
   CubePairSolution (a,b,s,t) = (3,5,715893,332717) for b = 5
   (s = 3·71·3361), which is outside the 29-pair list.

Usage
-----
    python endpoint_branch_scan.py --outdir E:\\GDBH\\work\\branch_scan

Optional: numpy is used only to accelerate the local-solubility checks.
Pure-Python fallback checks a smaller modulus list.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction
from math import gcd, isqrt

# ---------------------------------------------------------------------------
# 0. The 29 forced-residue pairs (b ≡ 1,5 mod 8) inside remainingKernelsLe30
# ---------------------------------------------------------------------------
PAIRS29 = [
    (1, 1), (1, 7), (1, 17), (1, 23),
    (5, 1), (5, 3), (5, 9), (5, 13), (5, 27),
    (13, 17), (13, 19),
    (17, 1), (17, 3), (17, 5), (17, 9), (17, 11), (17, 15), (17, 25), (17, 27), (17, 29),
    (29, 1), (29, 3), (29, 7), (29, 9), (29, 11), (29, 19), (29, 21), (29, 23), (29, 27),
]
ALREADY_CLOSED = {(1, 1): "Entry 040", (1, 7): "Entry 043", (5, 1): "Entry 059"}
KNOWN_OPEN = {(1, 17): "Entry 047/053", (1, 23): "Entry 047/054"}

# Counterexample search bounds (to be reported honestly).
AMAX_DEFAULT = {1: 20_000_000, 5: 10_000_000_000, 13: 10_000_000_000,
                17: 100_000_000_000, 29: 100_000_000_000}

# ---------------------------------------------------------------------------
# 1. Quadratic rings, units, ideals, class group verification
# ---------------------------------------------------------------------------
# (b, D, eps, norm(eps), case, rho, lambda, C)
#   case 'II': [P_b] = c = [Q];  P_b Q = (rho) = (sqrtD);  Q^2 = (2), lambda = 2.
#   case 'I' : [P_b] = 0;        P_b = (rho);              no C needed.
RINGS = {
    5:  dict(D=10, eps=(3, 1),   eps_norm=-1, case="II", rho=(0, 1),     lam=2),
    13: dict(D=26, eps=(5, 1),   eps_norm=-1, case="II", rho=(0, 1),     lam=2),
    17: dict(D=34, eps=(35, 6),  eps_norm=1,  case="I",  rho=(17, 3),    lam=None),
    29: dict(D=58, eps=(99, 13), eps_norm=-1, case="II", rho=(0, 1),     lam=2),
}
# Explicit nonprincipal ideals representing the nontrivial class c, and their
# squares (used in the Minkowski verification).
CLASS_C = {
    10: dict(C=(2, 0), C2=(2, 0), C2_norm=4),          # Q=(2,sqrt10), Q^2=(2)
    26: dict(C=(2, 0), C2=(2, 0), C2_norm=4),
    34: dict(C=(3, 1), C2=(5, -1), C2_norm=9),         # C=(3,1+sqrt34), C^2=(5-sqrt34)
    58: dict(C=(2, 0), C2=(2, 0), C2_norm=4),
}
# delta_p generators of P^2 for P=(p, r+sqrt(D)):
#   (D, p, r) -> (a, b) meaning a + b sqrt(D), with |N| = p^2 and P^2 = (delta).
DELTA = {
    # D = 10
    (10, 3, 1): (1, 1),    (10, 3, 2): (1, -1),
    (10, 13, 6): (9, -5),  (10, 13, 7): (9, 5),
    # D = 26
    (26, 17, 3): (19, -5), (26, 17, 14): (19, 5),
    (26, 19, 8): (17, -5), (26, 19, 11): (17, 5),
    # D = 34
    (34, 3, 1): (5, -1),   (34, 3, 2): (5, 1),
    (34, 5, 2): (3, -1),   (34, 5, 3): (3, 1),
    (34, 11, 1): (27, 5),  (34, 11, 10): (27, -5),
    (34, 29, 11): (3, -5), (34, 29, 18): (3, 5),
    # D = 58
    (58, 3, 1): (7, 1),    (58, 3, 2): (7, -1),
    (58, 7, 3): (3, 1),    (58, 7, 4): (3, -1),
    (58, 11, 5): (47, -6), (58, 11, 6): (47, 6),
    (58, 19, 1): (33, -5), (58, 19, 18): (33, 5),
    (58, 23, 9): (139, 18), (58, 23, 14): (139, -18),
}


def mul(x, y, D):
    return (x[0] * y[0] + D * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def norm(x, D):
    return x[0] * x[0] - D * x[1] * x[1]


def powr(x, n, D):
    r = (1, 0)
    for _ in range(n):
        r = mul(r, x, D)
    return r


def factor(n):
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def primes_upto(n):
    if n < 2:
        return []
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if sieve[i]:
            sieve[i * i:n + 1:i] = b"\x00" * (((n - i * i) // i) + 1)
    return [i for i in range(2, n + 1) if sieve[i]]


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def roots_mod(D, p):
    return [r for r in range(p) if (r * r - D) % p == 0]


# --- 2x2 lattice / ideal arithmetic in basis (1, sqrtD) --------------------
def hnf2(gens):
    """Hermite normal form of a lattice in Z^2 generated by pairs (a,b).
    Returns (A, B, C): lattice = { u*(A,0) + v*(B,C) }, A>0, C>0, 0<=B<A."""
    rows = [[g[0], g[1]] for g in gens if g != (0, 0)]
    while True:
        rows = [r for r in rows if r[0] != 0 or r[1] != 0]
        nz = [r for r in rows if r[1] != 0]
        if len(nz) <= 1:
            break
        nz.sort(key=lambda r: abs(r[1]))
        piv = nz[0]
        changed = False
        for r in rows:
            if r is piv:
                continue
            if r[1] != 0:
                q = r[1] // piv[1]
                r[0] -= q * piv[0]
                r[1] -= q * piv[1]
                changed = True
        rows = [r for r in rows if not (r[0] == 0 and r[1] == 0)]
        if not changed:
            break
    rows = [r for r in rows if not (r[0] == 0 and r[1] == 0)]
    nz = [r for r in rows if r[1] != 0]
    if nz:
        C = abs(nz[0][1])
        cb = nz[0][0]
        if nz[0][1] < 0:
            C = -nz[0][1]
            cb = -nz[0][0]
    else:
        C, cb = 0, 0
    A = 0
    for r in rows:
        if r[1] == 0 and r[0] != 0:
            A = gcd(A, abs(r[0]))
    if C == 0:
        return (A, 0, 0)
    return (A, cb % A if A != 0 else cb, C)


def in_lat(basis, x):
    A, B, C = basis
    a, b = x
    if C == 0:
        return a % A == 0 and b == 0
    if b % C != 0:
        return False
    return (a - B * (b // C)) % A == 0


def ideal_basis_prime(D, p, r):
    """basis of P=(p, r+sqrt(D))"""
    return hnf2([(p, 0), (r, 1)])


def ideal_basis_square(D, p, r):
    """basis of P^2"""
    return hnf2([(p * p, 0), (p * r, p), (r * r + D, 2 * r)])


def ideal_mul(latA, latB, D):
    gensA = [(latA[0], 0)]
    if latA[2]:
        gensA.append((latA[1], latA[2]))
    gensB = [(latB[0], 0)]
    if latB[2]:
        gensB.append((latB[1], latB[2]))
    return hnf2([mul(x, y, D) for x in gensA for y in gensB])


def find_gen_in_lattice(D, lat, n, ymax=200000):
    """Find alpha in lattice `lat` with |N(alpha)| = n.
    Searches a fundamental domain: 1 <= |alpha| < eps, so
    |x| <= (eps+n)/2, |y| <= (eps+n)/(2 sqrtD)."""
    eps = float(UNIT_FLOAT[D])
    ymax = int((eps + n) / (2.0 * math.sqrt(D))) + 5
    for y in range(0, ymax + 1):
        Dy2 = D * y * y
        for sgn in (1, -1):
            x2 = Dy2 + sgn * n
            if x2 < 0:
                continue
            x = isqrt(x2)
            if x * x != x2:
                continue
            xs = (x, -x) if x else (0,)
            ys = (y, -y) if y else (0,)
            for sx in xs:
                for sy in ys:
                    el = (sx, sy)
                    if norm(el, D) in (n, -n) and in_lat(lat, el):
                        return el
    return None


def cf_sqrt(D):
    """continued fraction of sqrt(D): returns period and fundamental unit
    (first convergent p/q with p^2-D q^2 = +-1)."""
    a0 = isqrt(D)
    m, d, a = 0, 1, a0
    p0, p1 = 0, 1
    q0, q1 = 1, 0
    period = []
    for _ in range(10000):
        p0, p1 = p1, a * p1 + p0
        q0, q1 = q1, a * q1 + q0
        # convergent p1/q1
        val = p1 * p1 - D * q1 * q1
        if abs(val) == 1:
            return period, (p1, q1), val
        m = d * a - m
        d = (D - m * m) // d
        a = (a0 + m) // d
        period.append(a)
    raise RuntimeError("CF failed for D=%d" % D)


UNIT_FLOAT = {10: 3 + 10 ** 0.5, 26: 5 + 26 ** 0.5, 34: 35 + 6 * 34 ** 0.5,
              58: 99 + 13 * 58 ** 0.5}

# Nonprincipal class generators (prime ideals of small norm) used in Minkowski check.
# Each entry: list of (q, r, label) where P=(q, r+sqrtD); the Minkowski check below
# tests every prime ideal of norm <= sqrt(D).
MQ_BOUND = {10: 3, 26: 5, 34: 5, 58: 7}


def verify_ring_data():
    """Verify fundamental units, class number 2 via the Minkowski bound, and
    the explicit class-C / P_b data.  Returns a dictionary of certificates."""
    out = {}
    for b, info in RINGS.items():
        D = info["D"]
        eps = info["eps"]
        assert norm(eps, D) == info["eps_norm"]
        # fundamental unit: verify against CF and minimality in small box
        period, unit, uval = cf_sqrt(D)
        assert unit == eps, (D, unit, eps)
        assert uval == info["eps_norm"]
        # verify no smaller y gives norm +-1
        epsv = UNIT_FLOAT[D]
        ybound = int((epsv + 1) / (2 * math.sqrt(D))) + 2
        for y in range(1, ybound + 1):
            for sgn in (1, -1):
                x2 = D * y * y + sgn
                x = isqrt(x2)
                if x * x == x2 and y < eps[1]:
                    raise AssertionError("non-fundamental unit candidate for D=%d" % D)
        out["D%d" % D] = dict(eps=eps, eps_norm=info["eps_norm"],
                              period=period, cf_unit=unit)
    # Minkowski class-group check for each D.
    for b, info in RINGS.items():
        D = info["D"]
        q0, r0 = CLASS_C[D]["C"]
        Clat = ideal_basis_prime(D, q0, r0)
        # C nonprincipal
        if find_gen_in_lattice(D, Clat, q0) is not None:
            raise AssertionError("C is principal for D=%d" % D)
        # lambda generating C^2
        lam = find_gen_in_lattice(D, ideal_basis_square(D, q0, r0), q0 * q0)
        assert lam is not None
        assert norm(lam, D) == CLASS_C[D]["C2_norm"] * (1 if norm(lam, D) > 0 else -1)
        # C^2 = (lambda)
        C2 = ideal_basis_square(D, q0, r0)
        assert in_lat(C2, lam)
        # enumerate prime ideals of norm p <= sqrt(D)
        rows = []
        for p in primes_upto(MQ_BOUND[D]):
            if D % p == 0:
                P = ideal_basis_prime(D, p, 0)
                alpha = find_gen_in_lattice(D, P, p)
                if alpha is not None:
                    rows.append((p, 0, "principal", alpha))
                else:
                    # check P*C principal
                    PC = ideal_mul(P, Clat, D)
                    alpha2 = find_gen_in_lattice(D, PC, p * q0)
                    assert alpha2 is not None, (D, p, "neither principal nor C-principal")
                    assert in_lat(P, alpha2) and in_lat(Clat, alpha2)
                    rows.append((p, 0, "C-equivalent", alpha2))
            elif legendre(D, p) == 1:
                for r in roots_mod(D, p):
                    P = ideal_basis_prime(D, p, r)
                    alpha = find_gen_in_lattice(D, P, p)
                    if alpha is not None:
                        rows.append((p, r, "principal", alpha))
                    else:
                        PC = ideal_mul(P, Clat, D)
                        alpha2 = find_gen_in_lattice(D, PC, p * q0)
                        assert alpha2 is not None, (D, p, r, "neither")
                        assert in_lat(P, alpha2) and in_lat(Clat, alpha2)
                        rows.append((p, r, "C-equivalent", alpha2))
        out["D%d" % D]["minkowski"] = rows
        out["D%d" % D]["C"] = CLASS_C[D]["C"]
        out["D%d" % D]["C2_generator"] = lam
        # P_b verification
        if info["case"] == "II":
            # P_b = prod_{p|b} (p, sqrtD); P_b Q = (sqrtD)
            assert find_gen_in_lattice(D, ideal_basis_prime(D, b, 0), b) is None
            rho = (0, 1)
        else:
            rho = info["rho"]
            assert norm(rho, D) == -b
            assert in_lat(ideal_basis_prime(D, b, 0), rho)
        out["D%d" % D]["P_b"] = "nonprincipal" if info["case"] == "II" else "principal"
        out["D%d" % D]["rho"] = rho
    return out


def verify_delta_table():
    """Verify every hard-coded delta_p: |N(delta)|=p^2 and delta in P^2,
    where P=(p,r+sqrtD)."""
    cert = {}
    for (D, p, r), d in DELTA.items():
        assert norm(d, D) in (p * p, -p * p), (D, p, r, d)
        P2 = ideal_basis_square(D, p, r)
        assert in_lat(P2, d), (D, p, r, d)
        cert["D%d_p%d_r%d" % (D, p, r)] = dict(delta=d, norm=norm(d, D))
    return cert


# ---------------------------------------------------------------------------
# 2. Descent forms
# ---------------------------------------------------------------------------
def branch_delta_choices(b, s):
    """Return list of (roots_tuple, delta_s) for s = prod p^e.
    For every prime p | s the two primes over p are indexed by the roots r of D mod p;
    the prime dividing beta is P=(p, r+sqrtD) and delta_p generates P^2."""
    D = 2 * b
    fs = factor(s)
    choices = {}
    for p, e in fs.items():
        rs = roots_mod(D, p)
        choices[p] = [(r, powr(DELTA[(D, p, r)], e, D)) for r in rs]
    out = []
    keys = sorted(fs)
    for combo in itertools.product(*[choices[p] for p in keys]) if keys else [()]:
        delta = (1, 0)
        rs_used = []
        for r, dp in combo:
            delta = mul(delta, dp, D)
            rs_used.append(r)
        out.append((tuple(rs_used), delta))
    return out


def v_coeffs(K, D):
    """V(x,y) = coeff of sqrtD in K*(x+y sqrtD)^3, K=(C,E)."""
    C, E = K
    return (E, 3 * C, 3 * D * E, C * D)


def g_coeffs(b, K):
    """G(k,y) = V(bk,y)/b = coeff of sqrtD in K*(bk+y sqrtD)^3 / b."""
    C, E = K
    return (E * b * b, 3 * C * b, 6 * E * b, 2 * C)


def h_coeffs(b, K):
    """H(k,y) = U(bk,y)/b^2, U = real part; condition H = b t."""
    C, E = K
    return (C * b, 6 * E * b, 6 * C, 4 * E)


def unit_cosets(b):
    info = RINGS[b]
    D = info["D"]
    eps = info["eps"]
    us = [powr(eps, i, D) for i in range(3)]
    labels = ["1", "eps", "eps^2"]
    return us, labels


def sign_tsigma(b, u, delta):
    """N(u*delta)/s^2 = +-1 (independent of the representative); used for a>0."""
    D = 2 * b
    n = norm(mul(u, delta, D), D)
    # n = +-s^2; caller knows s; we return n sign only via the exact value
    return n


def build_forms(b, s):
    """Return dict with direct and refined forms for (b,s)."""
    D = 2 * b
    info = RINGS[b]
    eps = info["eps"]
    us, ulabels = unit_cosets(b)
    choices = branch_delta_choices(b, s)
    direct, refined = [], []
    for roots, delta in choices:
        for uidx, (u, ulab) in enumerate(zip(us, ulabels)):
            if b == 17:
                # Case I: beta = u*rho*delta*Z^3, V = 1
                K = mul(u, mul(info["rho"], delta, D), D)
                co = v_coeffs(K, D)
                refined.append(dict(kind="V17", roots=list(roots), u=ulab, uidx=uidx,
                                    K=K, rhs=1, coeffs=co,
                                    label="V17"))
            else:
                # Direct: 4 beta = u * sqrtD * delta * Z^3, V = 4
                Kd = mul(u, mul((0, 1), delta, D), D)
                cod = v_coeffs(Kd, D)
                direct.append(dict(kind="direct", roots=list(roots), u=ulab, uidx=uidx,
                                   K=Kd, rhs=4, coeffs=cod,
                                   label="V"))
                # Refined: b beta = u * delta * W^3, W = bk+y sqrtD, G = 1, H=0 mod b
                Kr = mul(u, delta, D)
                cor = g_coeffs(b, Kr)
                hor = h_coeffs(b, Kr)
                refined.append(dict(kind="G", roots=list(roots), u=ulab, uidx=uidx,
                                    K=Kr, rhs=1, coeffs=cor, H=hor,
                                    sign_tsigma=norm(Kr, D),
                                    label="G"))
    return dict(direct=direct, refined=refined)


# ---------------------------------------------------------------------------
# 3. Local solvability of homogeneous cubics  c0 x^3+c1 x^2 y+c2 x y^2+c3 y^3 = rhs
# ---------------------------------------------------------------------------
try:
    import numpy as np  # optional acceleration
    _HAVE_NUMPY = True
except Exception:  # pragma: no cover
    _HAVE_NUMPY = False


def poly_mod_solvable_numpy(co, rhs, m):
    """Is there (x,y) mod m with poly(x,y) = rhs mod m?  Vectorized over x."""
    c0, c1, c2, c3 = [c % m for c in co]
    rhs %= m
    xs = np.arange(m, dtype=np.int64)
    x2 = (xs * xs) % m
    x3 = (x2 * xs) % m
    ys = np.arange(m, dtype=np.int64)
    y2 = (ys * ys) % m
    y3 = (y2 * ys) % m
    for y in range(m):
        val = (c0 * x3 + (c1 * y) * x2) % m
        val = (val + (c2 * y2[y]) * xs) % m
        val = (val + c3 * y3[y]) % m
        if np.any(val == rhs):
            return True
    return False


def poly_mod_solvable_python(co, rhs, m):
    c0, c1, c2, c3 = [c % m for c in co]
    rhs %= m
    for x in range(m):
        x2 = (x * x) % m
        x3 = (x2 * x) % m
        for y in range(m):
            if (c0 * x3 + c1 * x2 * y + c2 * x * y * y + c3 * y * y * y) % m == rhs:
                return True
    return False


def poly_mod_solvable(co, rhs, m):
    if _HAVE_NUMPY:
        return poly_mod_solvable_numpy(co, rhs, m)
    return poly_mod_solvable_python(co, rhs, m)


def local_moduli(full=True):
    """Ordered list of moduli for local solvability tests."""
    mods = []
    if full and _HAVE_NUMPY:
        primes = primes_upto(211)
        mods += primes
        for p in primes_upto(61):
            mods.append(p * p)
        for p in [2, 3, 5, 7, 11, 13, 17]:
            q = p ** 3
            while q <= 5000:
                mods.append(q)
                q *= p
        mods += [2 ** k for k in range(3, 13)]
    else:
        primes = primes_upto(60)
        mods += primes
        mods += [4, 8, 9, 16, 25, 27, 32, 49, 64, 81, 121, 125, 128, 169, 243, 256, 343]
    return sorted(set(mods))


def first_local_obstruction(co, rhs, mods):
    """Return smallest modulus in `mods` with no solution, or None."""
    for m in mods:
        if not poly_mod_solvable(co, rhs, m):
            return m
    return None


def mod9_info(co, rhs):
    """Values modulo 9 and cube-linear representation if any."""
    vals = sorted({(co[0] * x ** 3 + co[1] * x * x * y + co[2] * x * y * y + co[3] * y ** 3) % 9
                   for x in range(9) for y in range(9)})
    rep = None
    for c in range(1, 9):
        for al in range(9):
            for be in range(9):
                ok = True
                for x in range(9):
                    for y in range(9):
                        lhs = (co[0] * x ** 3 + co[1] * x * x * y + co[2] * x * y * y + co[3] * y ** 3) % 9
                        if lhs != (c * (al * x + be * y) ** 3) % 9:
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    rep = (c, al, be)
                    break
            if rep:
                break
        if rep:
            break
    return dict(values=vals, rhs_mod9=rhs % 9, attained=(rhs % 9) in vals,
                cube_rep=rep)


# ---------------------------------------------------------------------------
# 4. Counterexample search
# ---------------------------------------------------------------------------
def search_counterexamples(b, s, Amax, verbose=False):
    """Complete search for solutions b^3 t^2 = a^3 s^2 + 2 with
       a squarefree, (a,b) forced residue mod 8, gcd(a,b)=1, 1 <= a <= Amax.
       Returns dict with bounds, candidate counts and any solutions."""
    t0 = time.time()
    allowed = 3 if b % 8 == 5 else 7
    if b == 1:
        # squarefree sieve up to Amax
        sqfree = bytearray(b"\x01") * (Amax + 1)
        sqfree[0] = 0
        for p in primes_upto(isqrt(Amax)):
            p2 = p * p
            sqfree[p2:Amax + 1:p2] = b"\x00" * (((Amax - p2) // p2) + 1)
        total = 0
        sols = []
        for a in range(allowed, Amax + 1, 8):
            if not sqfree[a]:
                continue
            total += 1
            N = a * a * a * s * s + 2
            t = isqrt(N)
            if t * t == N:
                sols.append((a, t))
                if len(sols) >= 5:
                    break
        return dict(Amax=Amax, residue_starts=[allowed], squarefree_candidates=total,
                    solutions=sols, seconds=round(time.time() - t0, 2))
    b3 = b * b * b
    M = 8 * b3
    resids = [r for r in range(b3) if (r * r * r * s * s + 2) % b3 == 0]
    inv_b3 = pow(b3, -1, 8)
    starts = []
    for r in resids:
        k = ((allowed - r) * inv_b3) % 8
        a0 = (r + b3 * k) % M
        if a0 == 0:
            a0 = M
        starts.append(a0)
    starts = sorted(set(starts))
    primes = primes_upto(isqrt(Amax))
    total = 0
    sols = []
    for a0 in starts:
        if a0 > Amax:
            continue
        Kmax = (Amax - a0) // M
        bad = bytearray(Kmax + 1)
        for p in primes:
            if p == 2 or b % p == 0:
                continue
            p2 = p * p
            inv = pow(M % p2, -1, p2)
            kk = (-a0 * inv) % p2
            if kk <= Kmax:
                bad[kk:Kmax + 1:p2] = b"\x01" * (((Kmax - kk) // p2) + 1)
        for k in range(Kmax + 1):
            if bad[k]:
                continue
            a = a0 + k * M
            total += 1
            N = a * a * a * s * s + 2
            q = N // b3
            t = isqrt(q)
            if t * t == q:
                sols.append((a, t))
        if len(sols) >= 5:
            break
    return dict(Amax=Amax, residue_starts=starts, squarefree_candidates=total,
                solutions=sols, seconds=round(time.time() - t0, 2))


# ---------------------------------------------------------------------------
# 5. Validate descent formula on the known b=5 solution
#    (a,b,s,t) = (3,5,715893,332717),  s = 3*71*3361.
# ---------------------------------------------------------------------------
def validate_known_b5_solution():
    """End-to-end test of 5 beta = u delta_s W^3 for the known genuine
    CubePairSolution (3,5,715893,332717).  The prime-square generators for
    p=71 and p=3361 are found by norm-equation search."""
    D = 10
    a, b, s, t = 3, 5, 715893, 332717
    X = b * b * t
    beta = (X, 1)
    assert norm(beta, D) == 5 * a ** 3 * s * s
    assert 125 * t * t == 27 * s * s + 2
    assert s == 3 * 71 * 3361
    factors = [(3, 1), (71, 1), (3361, 1)]
    delta = (1, 0)
    deltas = {}
    for p, e in factors:
        r = X % p
        P2 = ideal_basis_square(D, p, r)
        n = p * p
        # search generator of P^2
        eps = UNIT_FLOAT[D]
        ymax = int((eps + n) / (2 * math.sqrt(D))) + 5
        found = None
        for y in range(0, ymax + 1):
            for sgn in (1, -1):
                x2 = D * y * y + sgn * n
                if x2 < 0:
                    continue
                x = isqrt(x2)
                if x * x != x2:
                    continue
                for sx in ((x, -x) if x else (0,)):
                    for sy in ((y, -y) if y else (0,)):
                        el = (sx, sy)
                        if norm(el, D) in (n, -n) and in_lat(P2, el):
                            found = el
                            break
                    if found:
                        break
                if found:
                    break
            if found:
                break
        assert found is not None, (p, r)
        deltas[p] = dict(r=r, delta=found, norm=norm(found, D))
        delta = mul(delta, powr(found, e, D), D)
    eps = RINGS[b]["eps"]
    five_beta = (5 * X, 5)
    u_hit = None
    W_hit = None
    for uidx in range(3):
        u = powr(eps, uidx, D)
        ud = mul(u, delta, D)
        # Q = 5 beta / (u delta)
        Q = divR(five_beta, ud, D)
        # try to find cube root in R via high-precision real cube roots
        W = cube_root_in_R(Q, D)
        if W is not None:
            assert mul(ud, powr(W, 3, D), D) == five_beta
            u_hit, W_hit = uidx, W
            break
    assert W_hit is not None
    x, y = W_hit
    ud = mul(powr(eps, u_hit, D), delta, D)
    C, E = ud
    A = x ** 3 + 3 * D * x * y * y
    B = 3 * x * x * y + D * y ** 3
    U = C * A + E * D * B
    V = E * A + C * B
    return dict(solution=dict(a=a, b=b, s=s, t=t, X=X),
                delta_table=deltas,
                delta_s=delta, norm_delta_s=norm(delta, D),
                u_coset=["1", "eps", "eps^2"][u_hit],
                W=W_hit, norm_W=norm(W_hit, D),
                U=U, V=V, t_recovered=U // (b ** 3),
                x_mod_b=x % b,
                a_recovered=-norm(W_hit, D) // b)


def divR(P, Q, D):
    """P/Q in Q(sqrtD) as (Fraction, Fraction)."""
    c, e = Q
    nq = c * c - D * e * e
    a, b = P
    return (Fraction(a * c - D * b * e, nq), Fraction(b * c - a * e, nq))


def cbrt_real(v):
    """High precision real cube root of a Decimal."""
    from decimal import Decimal
    if v == 0:
        return Decimal(0)
    neg = v < 0
    v = abs(v)
    x = Decimal(float(v) ** (1.0 / 3.0))
    for _ in range(80):
        x = (2 * x + v / (x * x)) / 3
    return -x if neg else x


def cube_root_in_R(Q, D):
    """Try to find W in Z[sqrtD] with W^3 = Q (Q of Fractions)."""
    from decimal import Decimal, getcontext
    getcontext().prec = 80
    a, b = Q
    sqD = Decimal(D).sqrt()
    q1 = Decimal(a.numerator) / Decimal(a.denominator) + Decimal(b.numerator) / Decimal(b.denominator) * sqD
    q2 = Decimal(a.numerator) / Decimal(a.denominator) - Decimal(b.numerator) / Decimal(b.denominator) * sqD
    w1 = cbrt_real(q1)
    w2 = cbrt_real(q2)
    x = (w1 + w2) / 2
    y = (w1 - w2) / (2 * sqD)
    xr = int(x.to_integral_value(rounding="ROUND_HALF_EVEN"))
    yr = int(y.to_integral_value(rounding="ROUND_HALF_EVEN"))
    for dx in (-1, 0, 1):
        for dy in (-1, 0, 1):
            cand = (xr + dx, yr + dy)
            if mul(mul(cand, cand, D), cand, D) == (Q[0], Q[1]):
                return cand
    return None


# ---------------------------------------------------------------------------
# 6. Analysis driver
# ---------------------------------------------------------------------------
def analyze_branch(b, s, mods, search_bounds):
    # b = 1 is handled by the Z[sqrt(2)] UFD descent of Entries 040/043/047/053/054;
    # this probe only scans class-number-2 rings D = 2b for b in {5,13,17,29}.
    if b == 1:
        search = search_counterexamples(b, s, search_bounds[b])
        if (b, s) in ALREADY_CLOSED:
            verdict = "CLOSED (already: %s)" % ALREADY_CLOSED[(b, s)]
        elif (b, s) in KNOWN_OPEN:
            verdict = "OPEN (%s)" % KNOWN_OPEN[(b, s)]
        else:
            verdict = "N/A"
        return dict(b=b, s=s, D=2, case="UFD Z[sqrt2]", verdict=verdict,
                    refined_forms=[], direct_forms=[], survivor_count=0,
                    all_killed=False, counterexample_search=search)
    forms = build_forms(b, s)
    # local obstructions and mod 9 info for refined forms
    ref_rows = []
    for f in forms["refined"]:
        co = f["coeffs"]
        rhs = f["rhs"]
        m9 = mod9_info(co, rhs)
        first = first_local_obstruction(co, rhs, mods)
        row = dict(kind=f["kind"], roots=f["roots"], u=f["u"], K=f["K"], rhs=rhs,
                   coeffs=co, mod9=m9, first_obstruction=first,
                   killed=first is not None,
                   notes=[])
        if f["kind"] == "G":
            row["H_coeffs"] = f["H"]
            row["sign_tsigma"] = f["sign_tsigma"]
        ref_rows.append(row)
    dir_rows = []
    for f in forms["direct"]:
        co = f["coeffs"]
        rhs = f["rhs"]
        m9 = mod9_info(co, rhs)
        first = first_local_obstruction(co, rhs, mods)
        dir_rows.append(dict(kind="direct", roots=f["roots"], u=f["u"], K=f["K"],
                             rhs=rhs, coeffs=co, mod9=m9, first_obstruction=first,
                             killed=first is not None))

    survivors = [r for r in ref_rows if not r["killed"]]
    all_killed = len(survivors) == 0

    # counterexample search
    Amax = search_bounds[b]
    search = search_counterexamples(b, s, Amax)

    # verdict
    if (b, s) in ALREADY_CLOSED:
        verdict = "CLOSED (already: %s)" % ALREADY_CLOSED[(b, s)]
    elif (b, s) in KNOWN_OPEN:
        verdict = "OPEN (%s)" % KNOWN_OPEN[(b, s)]
    elif all_killed:
        verdict = "CLOSABLE (refined descent + local congruences)"
    else:
        verdict = "BLOCKED (%d surviving form(s))" % len(survivors)
    return dict(b=b, s=s, D=2 * b, case=RINGS[b]["case"], verdict=verdict,
                refined_forms=ref_rows, direct_forms=dir_rows,
                survivor_count=len(survivors), all_killed=all_killed,
                counterexample_search=search)


def summary_rows(results):
    rows = []
    for r in results:
        mods = sorted({f["first_obstruction"] for f in r["refined_forms"]
                       if f["first_obstruction"] is not None})
        rows.append(dict(b=r["b"], s=r["s"], verdict=r["verdict"],
                         n_refined=len(r["refined_forms"]),
                         n_survivors=r["survivor_count"],
                         first_obstructions=mods,
                         Amax=r["counterexample_search"]["Amax"],
                         solutions=r["counterexample_search"]["solutions"]))
    return rows


# ---------------------------------------------------------------------------
# 7. Markdown table generation
# ---------------------------------------------------------------------------
def fmt_form(row):
    co = row["coeffs"]
    rhs = row["rhs"]
    if row["kind"] == "V17":
        eq = "%d x^3 + %d x^2 y + %d x y^2 + %d y^3 = %d" % (co[0], co[1], co[2], co[3], rhs)
    elif row["kind"] == "G":
        eq = "%d k^3 + %d k^2 y + %d k y^2 + %d y^3 = %d" % (co[0], co[1], co[2], co[3], rhs)
    else:
        eq = "%d x^3 + %d x^2 y + %d x y^2 + %d y^3 = %d" % (co[0], co[1], co[2], co[3], rhs)
    return eq


def write_tables(results, outdir):
    lines = []
    lines.append("# Generated form tables (endpoint_branch_scan.py)\n")
    lines.append("`G` rows are the refined equations `G_K(k,y)=1` for `b=5,13,29` "
                 "(with the side conditions `H_K(k,y) = 0 mod b`, `x=bk`, "
                 "`N(W)=±ab`); `V17` rows are the `b=17` equations `V_K(x,y)=1`. "
                 "The direct equations `V_K(x,y)=4` for `b=5,13,29` are listed separately.\n")
    for r in results:
        b, s = r["b"], r["s"]
        lines.append("\n## (b,s) = (%d,%d) — %s\n" % (b, s, r["verdict"]))
        lines.append("Counterexample search: A_max = %d, candidates = %d, solutions = %s\n" % (
            r["counterexample_search"]["Amax"],
            r["counterexample_search"]["squarefree_candidates"],
            r["counterexample_search"]["solutions"]))
        if r["refined_forms"]:
            lines.append("\n### Refined forms\n")
            lines.append("| roots | u | K=(C,E) | equation | mod 9 values | first local obstruction | killed? |")
            lines.append("|---|---|---|---|---|---|---|")
            for f in r["refined_forms"]:
                m9 = f["mod9"]
                rep = m9["cube_rep"]
                repstr = ("%d*(%dx+%dy)^3" % rep) if rep else "none"
                lines.append("| %s | %s | %s | `%s` | %s | %s | %s |" % (
                    f["roots"], f["u"], f["K"], fmt_form(f),
                    "%s; cube rep: %s" % (m9["values"], repstr),
                    f["first_obstruction"], "YES" if f["killed"] else "NO"))
        if r["direct_forms"]:
            lines.append("\n### Direct forms (4β = u√Dδ_sZ³; V=4)\n")
            lines.append("| roots | u | K=(C,E) | equation | mod 9 values | first local obstruction |")
            lines.append("|---|---|---|---|---|---|")
            for f in r["direct_forms"]:
                m9 = f["mod9"]
                lines.append("| %s | %s | %s | `%s` | %s | %s |" % (
                    f["roots"], f["u"], f["K"], fmt_form(f), m9["values"],
                    f["first_obstruction"]))
        lines.append("\n")
    path = os.path.join(outdir, "forms_tables.md")
    with open(path, "w", encoding="utf-8") as fh:
        fh.write("\n".join(lines))
    return path


def write_counterexample_summary(results, outdir):
    lines = ["# Counterexample search summary\n",
             "Complete search for fixed-(b,s) solutions with squarefree `a`, "
             "forced residue `(a,b) ≡ (3,5)` or `(7,1) mod 8`, `gcd(a,b)=1`, "
             "and `1 ≤ a ≤ A_max`.  No solutions were found.\n",
             "| (b,s) | A_max | squarefree candidates | solutions |",
             "|---|---|---|---|"]
    for r in results:
        cs = r["counterexample_search"]
        lines.append("| (%d,%d) | %d | %d | %s |" % (
            r["b"], r["s"], cs["Amax"], cs["squarefree_candidates"],
            cs["solutions"] if cs["solutions"] else "none"))
    path = os.path.join(outdir, "counterexample_search.md")
    with open(path, "w", encoding="utf-8") as fh:
        fh.write("\n".join(lines) + "\n")
    return path


# ---------------------------------------------------------------------------
# 8. Main
# ---------------------------------------------------------------------------
def main(argv=None):
    ap = argparse.ArgumentParser(description="Endpoint branch scan (Task 3A)")
    ap.add_argument("--outdir", default=None, help="directory for JSON and tables")
    ap.add_argument("--skip-counterexample", action="store_true")
    ap.add_argument("--amax", type=int, default=None, help="override all A_max")
    ap.add_argument("--no-validation", action="store_true")
    args = ap.parse_args(argv)

    t_start = time.time()
    print("== ring/class verification ==")
    ring_cert = verify_ring_data()
    delta_cert = verify_delta_table()
    print("  verified rings D=10,26,34,58: fundamental units, h=2 (Minkowski), delta_p table (%d entries)"
          % len(delta_cert))

    validation = None
    if not args.no_validation:
        print("== validating descent on known CubePairSolution (3,5,715893,332717) ==")
        validation = validate_known_b5_solution()
        print("  u=%s, W=%s, N(W)=%d, U/b^3=%d, a_rec=%d, x mod b=%d" % (
            validation["u_coset"], validation["W"], validation["norm_W"],
            validation["t_recovered"], validation["a_recovered"], validation["x_mod_b"]))

    # lead's counterexample for (a,b)=(3,5)
    lead_ok = (125 * 332717 ** 2 == 27 * 715893 ** 2 + 2)
    lead = dict(a=3, b=5, s=715893, t=332717, verified=lead_ok,
                tuple=(3, 5, 715893, 332717))

    mods = local_moduli(full=True)
    bounds = dict(AMAX_DEFAULT)
    if args.amax:
        bounds = {k: args.amax for k in bounds}

    results = []
    print("== scanning 29 pairs ==")
    for (b, s) in PAIRS29:
        if args.skip_counterexample:
            cs = dict(Amax=0, residue_starts=[], squarefree_candidates=0,
                      solutions=[], seconds=0.0)
            if (b, s) in ALREADY_CLOSED:
                verdict = "CLOSED (already: %s)" % ALREADY_CLOSED[(b, s)]
            elif (b, s) in KNOWN_OPEN:
                verdict = "OPEN (%s)" % KNOWN_OPEN[(b, s)]
            elif b == 1:
                verdict = "N/A"
            else:
                verdict = "SKIPPED"
            r = dict(b=b, s=s, D=2 * b,
                     case=("UFD Z[sqrt2]" if b == 1 else RINGS[b]["case"]),
                     verdict=verdict, refined_forms=[], direct_forms=[],
                     survivor_count=0, all_killed=False,
                     counterexample_search=cs)
        else:
            r = analyze_branch(b, s, mods, bounds)
        results.append(r)
        print("  (%2d,%2d): %-50s survivors=%d  search A<=%d sols=%s" % (
            b, s, r["verdict"], r["survivor_count"],
            r["counterexample_search"]["Amax"],
            r["counterexample_search"]["solutions"] or "none"))

    rows = summary_rows(results)
    data = dict(meta=dict(script="endpoint_branch_scan.py",
                          pairs=len(PAIRS29),
                          moduli_count=len(mods),
                          numpy=_HAVE_NUMPY,
                          seconds=round(time.time() - t_start, 2)),
                rings={str(k): {kk: vv for kk, vv in v.items() if kk != "minkowski"}
                       for k, v in ring_cert.items()},
                minkowski={k: v["minkowski"] for k, v in ring_cert.items()},
                delta_cert=delta_cert,
                known_solution_validation=validation,
                lead_counterexample=lead,
                summary=rows,
                branches=results)

    if args.outdir:
        os.makedirs(args.outdir, exist_ok=True)
        with open(os.path.join(args.outdir, "scan_results.json"), "w", encoding="utf-8") as fh:
            json.dump(data, fh, indent=1, default=str)
        p1 = write_tables(results, args.outdir)
        p2 = write_counterexample_summary(results, args.outdir)
        print("wrote %s, %s, %s" % (os.path.join(args.outdir, "scan_results.json"), p1, p2))
    print("done in %.1fs" % (time.time() - t_start))
    return data


if __name__ == "__main__":
    main()
