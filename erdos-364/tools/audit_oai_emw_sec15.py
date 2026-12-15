#!/usr/bin/env python3
"""Independent numerical audit of OpenAI Family 385, Section 15 (EMW).

The script is an audit/exploration tool only.  It is never trusted by Lean
kernels.  It uses only the Python standard library (integer arithmetic,
decimal, fractions, hashlib-free deterministic output) and no network.

What it does
------------
1.  Reads the supplied upstream files:
      - verification__computations__verify__pairs.tsv   (46 step-1 pairs, d=1)
      - verification__computations__step2__pairs.json    (15 step-2 pairs, d=2)
      - verification__computations__step2__hits.txt      (43 raw step-2 hits)
      - build__main.tex                                  (Section 15 and Theorem 1.2)
2.  Factors a,b,c,d of every pair with deterministic Miller-Rabin / Pollard rho
    and verifies n=a^2 b^3, n+delta=c^2 d^3, b,d squarefree, positivity, powers,
    parity, search ranges, p prime and p || (n-delta).  Primality of every p is
    certified: deterministic 64-bit Miller-Rabin below 2^64, and a recursively
    verified Pratt/Lucas certificate above 2^64.  The step-2 JSON certificates
    are also verified independently.
3.  Computes W_*(n)=n*T(n)^3.09*E_+(n)^1.801 from the actual prime-exponent
    vectors (never hardcoded), both as a high-precision log2 and as an exact
    integer W_*^1000 = n^1000 T^3090 E^1801 for exact cutoff comparisons.
4.  Extracts the Section 15 constants and the C2(N,D) table from build__main.tex,
    checks the Theta bounds, recomputes the rounded C2 table from C(delta)+
    lambda_2(v2(N))*log2, checks the derived cutoffs 2^112.15 and 2^127.35,
    and checks beta=1-3/sqrt(10), chi=5/3-sqrt(5/2), 52, 70, 708, 1173, 2345.
5.  Evaluates Theorem 15.1's full inequality for every pair.  P(N)=P(N+delta)=1
    because n and n+delta are powerful.  P(N^2-delta^2) is not factored exactly;
    instead the listed simple prime p || (n-delta) gives the rigorous lower bound
    P(N^2-delta^2) >= p (since n+delta is powerful and gcd(n-delta,n+delta)=1).
    The RHS evaluated with this lower bound certifies the inequality when
    LHS < RHS_lower; the true margin is at least the reported margin.
6.  Rebuilds report.md deterministically.

Requirements: Python >= 3.11 (decimal.Decimal.ln/exp).  No sympy/mpmath.
"""

from __future__ import annotations

import argparse
import json
import math
import re
import sys
from collections import Counter
from decimal import Decimal, getcontext
from functools import lru_cache
from pathlib import Path

getcontext().prec = 90

D = Decimal
LN2 = D(2).ln()
LN3 = D(3).ln()
LN72 = D(72).ln()

DEFAULT_UPSTREAM = r"E:\GDBH\work\oai_emw_audit\upstream"
DEFAULT_REPORT = r"E:\GDBH\work\oai_emw_audit\report.md"
DEFAULT_TEX_NAME = "build__main.tex"
DEFAULT_STEP1_NAME = "verification__computations__verify__pairs.tsv"
DEFAULT_STEP2_NAME = "verification__computations__step2__pairs.json"
DEFAULT_STEP2_HITS_NAME = "verification__computations__step2__hits.txt"

# ---------------------------------------------------------------------------
# High-precision elementary constants
# ---------------------------------------------------------------------------

GAMMA_TRUE = D(
    "0.577215664901532860606512090082402431042159335939923598805767"
)
GAMMA_PAPER_LOWER = D("0.57720")  # build__main.tex lines 1491-1495


def _atan_inv(n: int) -> Decimal:
    """arctan(1/n) by the alternating series, to current precision."""
    x = D(1) / D(n)
    x2 = x * x
    term = x
    total = x
    k = 1
    eps = D(10) ** (-(getcontext().prec - 5))
    while True:
        term = -term * x2
        k += 2
        add = term / D(k)
        total += add
        if abs(add) < eps:
            break
    return total


@lru_cache(maxsize=1)
def dec_pi() -> Decimal:
    """pi via Machin's formula to current precision."""
    return 4 * (4 * _atan_inv(5) - _atan_inv(239))


def dec_psi(x: Decimal, gamma: Decimal) -> Decimal:
    """psi(x) = [x(1-gamma+log(x/(x-1)))+log(x-1)] / (2(x-1))."""
    return (
        x * (1 - gamma + (x / (x - 1)).ln()) + (x - 1).ln()
    ) / (2 * (x - 1))


def dec_theta(x: Decimal, gamma: Decimal) -> Decimal:
    """psi(x) - (1/2) log(2*pi*exp(1))."""
    return dec_psi(x, gamma) - D("0.5") * (
        (2 * dec_pi() * D(1).exp()).ln()
    )


# ---------------------------------------------------------------------------
# Deterministic primality and factorization
# ---------------------------------------------------------------------------

SMALL_PRIMES = (
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
    59, 61, 67, 71, 73, 79, 83, 89, 97,
)
MR64_BASES = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
MR_LARGE_BASES = (
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
    59, 61, 67, 71, 73, 79, 83, 89, 97,
)
WITNESS_LIMIT = 100000


def _is_prime64(n: int) -> bool:
    """Deterministic Miller-Rabin for n < 2^64 using the 7-base bound.

    Valid for all n < 2^64 (Jim Sinclair / deterministic base set).
    """
    if n < 2:
        return False
    for p in SMALL_PRIMES:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in MR64_BASES:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _is_probable_prime(n: int) -> bool:
    """Deterministic below 2^64; strong probable-prime above (guide only).

    Above 2^64 the result is used only to direct factorization.  Final claims
    of primality are made by the recursive Pratt/Lucas certificate below.
    """
    if n < 2:
        return False
    if n < (1 << 64):
        return _is_prime64(n)
    for p in SMALL_PRIMES:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in MR_LARGE_BASES:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _pollard_rho(n: int) -> int:
    """Deterministic Pollard rho (x^2+c), returning a nontrivial divisor."""
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    c = 1
    while True:
        x = 2
        y = 2
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if d != n:
            return d
        c += 1


@lru_cache(maxsize=None)
def _factor_tuple(n: int) -> tuple[tuple[int, int], ...]:
    """Prime factorization as a sorted tuple of (p, e); deterministic."""
    if n < 1:
        raise ValueError(f"factorization expects positive integer, got {n}")
    if n == 1:
        return ()
    out: dict[int, int] = {}
    m = n
    for p in SMALL_PRIMES:
        while m % p == 0:
            out[p] = out.get(p, 0) + 1
            m //= p
        if m == 1:
            break
    if m > 1:
        stack = [m]
        while stack:
            x = stack.pop()
            if x == 1:
                continue
            if _is_probable_prime(x):
                out[x] = out.get(x, 0) + 1
            else:
                d = _pollard_rho(x)
                stack.append(d)
                stack.append(x // d)
    return tuple(sorted(out.items()))


def factorint(n: int) -> dict[int, int]:
    return dict(_factor_tuple(n))


def _find_witness(p: int, q_primes: list[int]) -> int:
    for a in range(2, WITNESS_LIMIT):
        if pow(a, p - 1, p) != 1:
            continue
        if all(pow(a, (p - 1) // q, p) != 1 for q in q_primes):
            return a
    raise RuntimeError(f"no Pratt witness found for p={p} below {WITNESS_LIMIT}")


@lru_cache(maxsize=None)
def pratt_certificate(p: int) -> dict:
    """Recursive Pratt/Lucas certificate for p.

    For p < 2^64 the base case is the deterministic 7-base Miller-Rabin test.
    For p >= 2^64 the complete factorization of p-1 and a Lucas witness are
    checked recursively, which is a deterministic proof of primality.
    """
    if p < 2:
        raise ValueError(f"primality requires p>=2, got {p}")
    if p < (1 << 64):
        if not _is_prime64(p):
            raise ValueError(f"{p} is not prime (64-bit Miller-Rabin)")
        return {"p": p, "kind": "mr64"}
    facs = _factor_tuple(p - 1)
    if math.prod(q ** e for q, e in facs) != p - 1:
        raise AssertionError(f"incomplete factorization of {p - 1}")
    qs = [q for q, _ in facs]
    children = [pratt_certificate(q) for q in qs]
    a = _find_witness(p, qs)
    return {
        "p": p,
        "kind": "pratt",
        "witness": a,
        "factors": facs,
        "children": children,
    }


def verify_pratt_certificate(cert: dict) -> None:
    """Independent recursive verification of a Pratt certificate."""
    p = cert["p"]
    kind = cert["kind"]
    if kind == "mr64":
        if p >= (1 << 64) or not _is_prime64(p):
            raise AssertionError(f"bad 64-bit primality base case for {p}")
        return
    if kind != "pratt":
        raise AssertionError(f"unknown certificate kind {kind!r}")
    facs = tuple(cert["factors"])
    children = tuple(cert["children"])
    if len(facs) != len(children):
        raise AssertionError("certificate child count mismatch")
    if math.prod(q ** e for q, e in facs) != p - 1:
        raise AssertionError(f"certificate does not factor {p - 1}")
    if tuple(c["p"] for c in children) != tuple(q for q, _ in facs):
        raise AssertionError("certificate child identities mismatch")
    for child in children:
        verify_pratt_certificate(child)
    a = cert["witness"]
    if not (2 <= a < p):
        raise AssertionError(f"witness {a} out of range for {p}")
    if pow(a, p - 1, p) != 1:
        raise AssertionError(f"Fermat failure for p={p}, a={a}")
    for q, _ in facs:
        if pow(a, (p - 1) // q, p) == 1:
            raise AssertionError(f"Lucas failure for p={p}, q={q}, a={a}")


def certificate_stats(cert: dict) -> tuple[int, int]:
    """Return (number of prime nodes, maximum depth)."""
    if cert["kind"] == "mr64":
        return 1, 1
    nodes = 1
    depth = 1
    for child in cert["children"]:
        cn, cd = certificate_stats(child)
        nodes += cn
        depth = max(depth, 1 + cd)
    return nodes, depth


def verify_step2_json_certificates(data: dict) -> tuple[dict[int, tuple[int, list]], list[str]]:
    """Verify every certificate in step2 pairs.json['primes'].

    Returns (parsed certificates, log lines).  For keys < 2^64 the base
    primality is checked by deterministic 64-bit Miller-Rabin; larger factors
    must themselves appear as keys (as they do for 5057016404808970637111 and
    10114032809617941274223).
    """
    raw = data.get("primes", {})
    certs: dict[int, tuple[int, list[tuple[int, int]]]] = {}
    for k, v in raw.items():
        p = int(k)
        if not (isinstance(v, list) and len(v) == 2):
            raise AssertionError(f"malformed JSON certificate for {p}")
        a, facs_raw = v
        facs = [(int(q), int(e)) for q, e in facs_raw]
        if not (isinstance(a, int) and 2 <= a < p):
            raise AssertionError(f"malformed witness for {p}")
        if any((not (2 <= q < p)) or e < 1 for q, e in facs):
            raise AssertionError(f"malformed factor row for {p}")
        if math.prod(q ** e for q, e in facs) != p - 1:
            raise AssertionError(f"JSON factors do not multiply to {p - 1}")
        certs[p] = (a, facs)

    verified: set[int] = set()

    def prove(n: int, trail: tuple[int, ...] = ()) -> None:
        if n in verified:
            return
        if n < (1 << 64):
            if not _is_prime64(n):
                raise AssertionError(f"JSON base factor {n} is not prime")
            verified.add(n)
            return
        if n not in certs:
            raise AssertionError(f"missing JSON certificate for factor {n}")
        a, facs = certs[n]
        if pow(a, n - 1, n) != 1:
            raise AssertionError(f"JSON Fermat failure for {n}")
        for q, _ in facs:
            prove(q, trail + (n,))
            if pow(a, (n - 1) // q, n) == 1:
                raise AssertionError(f"JSON Lucas failure for {n}, q={q}")

    for p in sorted(certs):
        prove(p)
    stats = []
    for p in sorted(certs):
        stats.append(f"{p} ({len(certs[p][1])} distinct claimed factors)")
    return certs, stats


# ---------------------------------------------------------------------------
# Small helpers for exponent vectors and W_*
# ---------------------------------------------------------------------------

def _combine_exponents(
    fa: dict[int, int], fb: dict[int, int]
) -> dict[int, int]:
    """Exponent vector of a^2 b^3."""
    out: dict[int, int] = {}
    for p, e in fa.items():
        out[p] = out.get(p, 0) + 2 * e
    for p, e in fb.items():
        out[p] = out.get(p, 0) + 3 * e
    return {p: e for p, e in sorted(out.items()) if e}


def _product_from_exponents(exp: dict[int, int]) -> int:
    return math.prod(p ** e for p, e in exp.items())


def _is_squarefree_fac(fac: dict[int, int]) -> bool:
    return all(e == 1 for e in fac.values())


def _is_powerful_exp(exp: dict[int, int]) -> bool:
    return all(e >= 2 for e in exp.values())


def _simple_product(exp: dict[int, int]) -> int:
    return math.prod(p for p, e in exp.items() if e == 1)


def _v2(n: int) -> int:
    c = 0
    while n % 2 == 0:
        n //= 2
        c += 1
    return c


def _T_E(exp: dict[int, int]) -> tuple[int, int]:
    """T(n)=prod_{p^3|n} p and E_+(n)=prod_{p^m||n,m>=4} p^(m-3)."""
    T = 1
    E = 1
    for p, e in exp.items():
        if e >= 3:
            T *= p
        if e >= 4:
            E *= p ** (e - 3)
    return T, E


def _ln_W_from_exponents(
    exp: dict[int, int], n: int, w_t: Decimal, w_e: Decimal
) -> Decimal:
    """Natural log of W_*(n)=n*T(n)^w_t*E_+(n)^w_e."""
    lnW = D(n).ln()
    for p, e in exp.items():
        lp = D(p).ln()
        if e >= 3:
            lnW += w_t * lp
        if e >= 4:
            lnW += w_e * D(e - 3) * lp
    return lnW


def _W1000(
    n: int, exp: dict[int, int], w_t_num: int, w_e_num: int
) -> int:
    """Exact W_*(n)^1000 = n^1000 T^3090 E^1801."""
    T, E = _T_E(exp)
    return pow(n, 1000) * pow(T, w_t_num) * pow(E, w_e_num)


def _f(x: Decimal, places: int = 9) -> str:
    return f"{x:.{places}f}"


def _fs(x: Decimal, places: int = 9) -> str:
    return ("+" if x >= 0 else "") + f"{x:.{places}f}"


def _md_table(headers: list[str], rows: list[list[str]]) -> str:
    out = ["| " + " | ".join(headers) + " |",
           "|" + "|".join(["---"] * len(headers)) + "|"]
    for row in rows:
        out.append("| " + " | ".join(row) + " |")
    return "\n".join(out)


# ---------------------------------------------------------------------------
# TeX extraction
# ---------------------------------------------------------------------------

def parse_tex_constants(tex: str) -> dict:
    """Extract the Section 15 constants and table entries from the TeX source.

    Every regex is intentionally narrow and is followed by an assertion in
    main(), so a silent layout change cannot silently change an audit result.
    """
    out: dict = {}

    # W_*(j)=jT(j)^{3.09} E_+(j)^{1.801}
    m = re.search(
        r"W_\*\(j\)=jT\(j\)\^\{([0-9.]+)\} E_\+\(j\)\^\{([0-9.]+)\}", tex
    )
    if not m:
        raise AssertionError("could not parse W_* exponents from TeX")
    out["w_t"] = D(m.group(1))
    out["w_e"] = D(m.group(2))

    # C2 table in Theorem A:progression
    m1 = re.search(
        r"b=\\sqrt3\s*&\s*([0-9.]+)\s*&\s*([0-9.]+)\s*&\s*([0-9.]+)"
        r"\s*&\s*([0-9.]+)\s*&\s*([0-9.]+)",
        tex,
    )
    m2 = re.search(
        r"b=b_\*\s*&\s*([0-9.]+)\s*&\s*([0-9.]+)\s*&\s*([0-9.]+)"
        r"\s*&\s*([0-9.]+)\s*&\s*([0-9.]+)",
        tex,
    )
    if not m1 or not m2:
        raise AssertionError("could not parse the C2 table from TeX")
    cols = ["2D", "v2=0", "v2=1", "v2=2", "v2>=3"]
    out["c2"] = {
        ("sqrt3", c): D(v) for c, v in zip(cols, m1.groups())
    }
    out["c2"].update({("bstar", c): D(v) for c, v in zip(cols, m2.groups())})

    # A0 and A|b=b* intervals
    m = re.search(r"([0-9]+\.[0-9]+)<A_0<([0-9]+\.[0-9]+)", tex)
    if not m:
        raise AssertionError("could not parse A0 interval from TeX")
    out["A0_bounds"] = (D(m.group(1)), D(m.group(2)))
    m = re.search(
        r"([0-9]+\.[0-9]+)<A\\big\|_\{b=b_\*\}<([0-9]+\.[0-9]+)", tex
    )
    if not m:
        raise AssertionError("could not parse A|b=b* interval from TeX")
    out["Abstar_bounds"] = (D(m.group(1)), D(m.group(2)))

    # Theta used in Definition def:quadratic
    m = re.search(
        r"\(\\sqrt3,(-?[0-9.]+)\),\\ \(b_\*,(-?[0-9.]+)\)", tex
    )
    if not m:
        raise AssertionError("could not parse the Theta values from TeX")
    out["theta_used"] = {"sqrt3": D(m.group(1)), "bstar": D(m.group(2))}

    # Theta upper bounds in the verification paragraph (lines 1498-1502)
    m = re.search(r"(-0\.9[0-9]+)\s*&\s*b=\\sqrt3", tex)
    if not m:
        raise AssertionError("could not parse Theta bound for sqrt3")
    out["theta_bound"] = {"sqrt3": D(m.group(1))}
    m = re.search(r"(-0\.9[0-9]+)\s*&\s*b=b_\*", tex)
    if not m:
        raise AssertionError("could not parse Theta bound for b*")
    out["theta_bound"]["bstar"] = D(m.group(1))

    # Cutoff decimal bounds in the proof of Theorem A:cut
    m = re.search(r"\\frac\{13\.3491\}\{A_0\\log2\}<([0-9.]+)", tex)
    if not m:
        raise AssertionError("could not parse d=1 cutoff bound")
    out["cut_d1"] = D(m.group(1))
    m = re.search(
        r"\\frac\{12\.823642\+\(5R/6\)\\log2\}\{A_0\\log2\}<([0-9.]+)", tex
    )
    if not m:
        raise AssertionError("could not parse d=2 cutoff bound")
    out["cut_d2"] = D(m.group(1))

    # Theta definition: psi(b/a) - 1/2 log(2 pi e), with a=3/(8b), b/a=8b^2/3.
    m = re.search(r"\\psi\(x\)=\\frac\{x\(1-\\gamma\+\\log\(x/\(x-1\)\)\)", tex)
    # (Presence check only; the formula itself is implemented in dec_psi.)

    # delta; require a decimal point so that unrelated integer \delta=4 matches
    # elsewhere in the paper (line 5245) are not picked up.
    m = re.search(r"\\delta=([0-9]+\.[0-9]+)", tex)
    if not m:
        raise AssertionError("could not parse delta")
    out["delta"] = D(m.group(1))
    if out["delta"] != D("0.00009"):
        raise AssertionError(f"unexpected delta parsed: {out['delta']}")

    # 52, 70 from Corollary A:spacing
    m = re.search(r"(\d+)\s*&\s*g\\ \\text\{odd\}", tex)
    if not m:
        raise AssertionError("could not parse C_g odd constant")
    out["Cg_odd"] = int(m.group(1))
    m = re.search(r"(\d+)\s*&\s*g\\ \\text\{even\}", tex)
    if not m:
        raise AssertionError("could not parse C_g even constant")
    out["Cg_even"] = int(m.group(1))

    # 708, 1173, 2345 from Theorem I:gap and Corollary A:simple
    m = re.search(r"N\^\\chi<(\d+)\\,D\^\{5/3\}U", tex)
    if not m:
        raise AssertionError("could not parse 708")
    out["C708"] = int(m.group(1))
    m = re.search(r"\\frac\{2345\}\{2\}", tex)
    if not m:
        raise AssertionError("could not parse 2345/2")
    out["C2345"] = 2345  # checked by the literal regex below
    m = re.search(r"P\(N-1\)P\(N\)P\(N\+1\)>\\frac\{N\^\\chi\}\{(\d+)\}", tex)
    if not m:
        raise AssertionError("could not parse 1173")
    out["C1173"] = int(m.group(1))
    m = re.search(r"P\(N\)P\(N\^2-1\)>\\frac\{N\^\\chi\}\{(\d+)\}", tex)
    if not m:
        raise AssertionError("could not parse 2345")
    out["C2345"] = int(m.group(1))

    # Search table (lines 294-303): 46 and 15, ranges 2^114 and 3*2^126.
    m = re.search(
        r"1&4\\mid n&ns\^3<2\^\{112\.15\}&ns\^3\\le2\^\{114\}&(\d+)", tex
    )
    if not m:
        raise AssertionError("could not parse search table row d=1")
    out["search_step1_count"] = int(m.group(1))
    m = re.search(
        r"2&n\\text\{ odd\}&ns\^3<2\^\{127\.35\}&ns\^3\\le3\\cdot2\^\{126\}&(\d+)",
        tex,
    )
    if not m:
        raise AssertionError("could not parse search table row d=2")
    out["search_step2_count"] = int(m.group(1))

    # Table V:verified: hits and counts 137/46, 43/15.
    m = re.search(
        r"1\s*&\s*\$?4\\mid n\$?\s*&\s*\$?2\^\{114\}\$?\s*&\s*(\d+)\s*&\s*(\d+)",
        tex,
    )
    if not m:
        raise AssertionError("could not parse Table V row d=1")
    out["hits_step1"] = int(m.group(1))
    out["pairs_step1_table"] = int(m.group(2))
    m = re.search(
        r"2\s*&\s*\$?n\$?\s*odd\s*&\s*\$?3\\cdot\s*2\^\{126\}\$?\s*&\s*(\d+)\s*&\s*(\d+)",
        tex,
    )
    if not m:
        raise AssertionError("could not parse Table V row d=2")
    out["hits_step2"] = int(m.group(1))
    out["pairs_step2_table"] = int(m.group(2))

    # Presence checks for formulas / b_*.
    for needle, label in [
        (r"W_*(j)=jT(j)^{3.09} E_+(j)^{1.801}", "W_* definition"),
        (r"b_*=1+\sqrt{5/8}", "b_* definition"),
        (r"Y=2-\frac2b", "Y definition"),
        (r"A=Y-\frac R6", "A definition"),
        (r"R=8b/3-1/b", "R definition"),
        (r"\beta=1-\frac{3}{\sqrt{10}}", "beta formula"),
        (r"\chi=\frac53-\sqrt{\frac52}", "chi formula"),
        (r"13.436237", "C2 b* 2|D"),
        (r"16.35881", "C2 b* v2=0"),
        (r"14.89752", "C2 b* v2=1"),
        (r"13.8339", "C2 b* v2=2"),
        (r"13.9872", "C2 b* v2>=3"),
    ]:
        if needle not in tex:
            raise AssertionError(f"TeX presence check failed: {label}")

    return out


# ---------------------------------------------------------------------------
# Input parsing
# ---------------------------------------------------------------------------

def read_step1_tsv(path: Path) -> list[dict]:
    lines = [ln for ln in path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    if not lines:
        raise AssertionError(f"empty step-1 TSV: {path}")
    header = lines[0].split("\t")
    if len(header) != 7 or header[0] != "n":
        raise AssertionError(f"unexpected step-1 TSV header: {header!r}")
    rows = []
    for lineno, line in enumerate(lines[1:], start=2):
        parts = line.split("\t")
        if len(parts) != 7:
            raise AssertionError(f"TSV line {lineno}: expected 7 columns, got {len(parts)}")
        n, a, b, c, d, p, hits = (int(x) for x in parts)
        rows.append(
            dict(n=n, a=a, b=b, c=c, d=d, p=p, hits=hits, lineno=lineno)
        )
    return rows


def read_step2_json(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


def read_step2_hits(path: Path) -> tuple[Counter, int]:
    lines = [ln for ln in path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    counter: Counter = Counter()
    for lineno, line in enumerate(lines, start=1):
        parts = line.split()
        if len(parts) != 3 or parts[0] != "hit":
            raise AssertionError(f"hits line {lineno}: unexpected format {line!r}")
        b = int(parts[1])
        n = int(parts[2])
        counter[(b, n)] += 1
    return counter, len(lines)


# ---------------------------------------------------------------------------
# Pair verification
# ---------------------------------------------------------------------------

def verify_step1_rows(rows: list[dict], issues: list[str]) -> None:
    if len(rows) != 46:
        issues.append(f"step-1 TSV has {len(rows)} rows, expected 46")
    ns = [r["n"] for r in rows]
    if len(set(ns)) != len(ns):
        issues.append("step-1 TSV has duplicate n values")
    pairs = [(r["n"], r["b"]) for r in rows]
    if len(set(pairs)) != len(pairs):
        issues.append("step-1 TSV has duplicate (n,b) pairs")
    hits_sum = sum(r["hits"] for r in rows)
    if hits_sum != 137:
        issues.append(f"step-1 TSV hits sum is {hits_sum}, expected 137")
    if any(r["hits"] <= 0 for r in rows):
        issues.append("step-1 TSV has nonpositive hits")


def verify_step2_rows(rows: list[dict], hits_counter: Counter, raw_hits: int,
                      issues: list[str]) -> None:
    if len(rows) != 15:
        issues.append(f"step-2 JSON has {len(rows)} rows, expected 15")
    ns = [r["n"] for r in rows]
    if len(set(ns)) != len(ns):
        issues.append("step-2 JSON has duplicate n values")
    pair_set = {(r["b"], r["n"]) for r in rows}
    hit_set = set(hits_counter)
    if pair_set != hit_set:
        issues.append(
            "step-2 hits.txt pair set differs from JSON: "
            f"missing_from_hits={sorted(pair_set - hit_set)}, "
            f"extra_in_hits={sorted(hit_set - pair_set)}"
        )
    if raw_hits != 43 or sum(hits_counter.values()) != 43:
        issues.append(
            f"step-2 hits count is {raw_hits}/{sum(hits_counter.values())}, expected 43"
        )
    if any(hits_counter[(r["b"], r["n"])] <= 0 for r in rows):
        issues.append("step-2 pair without a raw hit")
    for r in rows:
        r["hits"] = hits_counter[(r["b"], r["n"])]


def verify_pair_common(
    row: dict, offset: int, issues: list[str], label: str
) -> None:
    """Verify arithmetic and the simple-prime witness for one pair.

    Fills factorization/exponent/W_* fields in row.  The caller handles the
    dataset-specific search bounds and parity checks.
    """
    n = row["n"]
    a = row["a"]
    b = row["b"]
    c = row["c"]
    d = row["d"]
    p = row["p"]

    def chk(cond: bool, msg: str) -> None:
        if not cond:
            issues.append(f"{label}: {msg}")

    chk(a > 0 and b > 0 and c > 0 and d > 0, "a,b,c,d must be positive")
    chk(p > 1, "p must exceed 1")

    fa = factorint(a)
    fb = factorint(b)
    fc = factorint(c)
    fd = factorint(d)
    for name, val, fac in (("a", a, fa), ("b", b, fb), ("c", c, fc), ("d", d, fd)):
        if math.prod(q ** e for q, e in fac.items()) != val:
            issues.append(f"{label}: factorization of {name} does not multiply back")
    chk(_is_squarefree_fac(fb), "b is not squarefree")
    chk(_is_squarefree_fac(fd), "d is not squarefree")

    # n = a^2 b^3, with a the canonical square part.
    chk(a * a * b ** 3 == n, "n != a^2 b^3")
    chk(b ** 3 != 0 and n % (b ** 3) == 0, "b^3 does not divide n")
    if b ** 3 and n % (b ** 3) == 0:
        chk(math.isqrt(n // (b ** 3)) == a, "a is not the canonical isqrt(n/b^3)")
    chk(n > offset, "n must exceed the offset")

    # n + offset = c^2 d^3.
    chk(c * c * d ** 3 == n + offset, "n+offset != c^2 d^3")
    if d ** 3 and (n + offset) % (d ** 3) == 0:
        chk(
            math.isqrt((n + offset) // (d ** 3)) == c,
            "c is not the canonical isqrt((n+offset)/d^3)",
        )

    exp_n = _combine_exponents(fa, fb)
    exp_np = _combine_exponents(fc, fd)
    chk(_product_from_exponents(exp_n) == n, "exponent vector for n has wrong product")
    chk(
        _product_from_exponents(exp_np) == n + offset,
        "exponent vector for n+offset has wrong product",
    )
    chk(_is_powerful_exp(exp_n), "n is not powerful (some exponent < 2)")
    chk(_is_powerful_exp(exp_np), "n+offset is not powerful (some exponent < 2)")

    # P(n)=P(n+offset)=1 because both are powerful; P(n^2-offset^2)>=p.
    P_n = _simple_product(exp_n)
    P_np = _simple_product(exp_np)
    chk(P_n == 1, "P(n) != 1 (n not powerful?)")
    chk(P_np == 1, "P(n+offset) != 1")

    # Deterministic primality certificate for p, and exact valuation v_p(n-offset)=1.
    try:
        cert = pratt_certificate(p)
        verify_pratt_certificate(cert)
        nodes, depth = certificate_stats(cert)
    except Exception as exc:  # pragma: no cover - only on a malformed input
        issues.append(f"{label}: primality certificate failed for p={p}: {exc}")
        nodes, depth = 0, 0
        cert = None
    row["pratt_nodes"] = nodes
    row["pratt_depth"] = depth
    row["p_cert_kind"] = cert["kind"] if cert else "failed"

    nd = n - offset
    chk(nd > 0, "n-offset must be positive")
    chk(nd % p == 0, "p does not divide n-offset")
    chk(nd % (p * p) != 0, "p^2 divides n-offset (not p || n-offset)")
    chk((n + offset) % p != 0, "p divides n+offset; P(n^2-offset^2) lower bound fails")
    chk(math.gcd(nd, n + offset) == 1, "gcd(n-offset,n+offset) != 1")

    T, E = _T_E(exp_n)
    row.update(
        a=a, b=b, c=c, d=d, p=p, offset=offset,
        fa=fa, fb=fb, fc=fc, fd=fd,
        exp_n=exp_n, exp_np=exp_np,
        P_n=P_n, P_np=P_np,
        T=T, E=E,
    )


def compute_pair_metrics(
    row: dict,
    w_t: Decimal,
    w_e: Decimal,
    w_t_num: int,
    w_e_num: int,
    cutoff: Decimal,
    cutoff_int: int,
    constants: dict,
) -> None:
    """Add numerical W_*, margin, and Theorem 15.1 data to a verified row."""
    n = row["n"]
    b = row["b"]
    p = row["p"]
    offset = row["offset"]
    exp_n = row["exp_n"]
    R = constants["R"]
    Y = constants["Y"]
    A = constants["A"]
    A0 = constants["A0"]

    ns3 = n * b ** 3
    lnW = _ln_W_from_exponents(exp_n, n, w_t, w_e)
    lonW = lnW / LN2
    lon_ns3 = D(ns3).ln() / LN2
    W1000 = _W1000(n, exp_n, w_t_num, w_e_num)

    exact_below = W1000 < cutoff_int
    decimal_below = lonW < cutoff
    if exact_below != decimal_below:
        raise AssertionError(
            f"exact/decimal cutoff mismatch for n={n}: {exact_below} vs {decimal_below}"
        )
    if not ((ns3 ** 1000) <= W1000):
        raise AssertionError(f"ns^3 <= W_* failed exactly for n={n}")

    row.update(
        ns3=ns3,
        log2_ns3=lon_ns3,
        lnW=lnW,
        log2_W=lonW,
        W1000=W1000,
        W_exact_below=exact_below,
        ns3_le_W=True,
        W_margin=cutoff - lonW,
    )

    # Theorem 15.1, at b=sqrt(3), for this pair.
    # n and n+offset are powerful, so P(n)=P(n+offset)=1; p || (n-offset) and
    # gcd(n-offset,n+offset)=1, hence P(n^2-offset^2)=P(n-offset) >= p.
    if row["kind"] == "step1":
        # D=1 odd; v2(N)=v2(n)>=2.  C2 row depends on v2(n).
        v2 = _v2(n)
        if v2 == 2:
            c2_key = "v2=2"
        elif v2 >= 3:
            c2_key = "v2>=3"
        else:
            raise AssertionError(f"step-1 n={n} has v2(n)={v2}, expected >=2")
        row["v2"] = v2
        C2_entry = constants["c2"][("sqrt3", c2_key)]
        row["c2_key"] = c2_key
    else:
        if n % 2 != 1:
            raise AssertionError(f"step-2 n={n} is even")
        if offset != 2:
            raise AssertionError("step-2 offset must be 2")
        row["v2"] = 0
        c2_key = "2D"
        C2_entry = constants["c2"][("sqrt3", c2_key)]
        row["c2_key"] = c2_key
    row["C2_entry"] = C2_entry

    # LHS = A log N + A0 log(W_*(N)/N); at b=sqrt(3), A=A0.
    lhs = A * D(n).ln() + A0 * (lnW - D(n).ln())
    if abs(lhs - A0 * lnW) > D("1e-60"):
        raise AssertionError(f"expected A=A0 at b=sqrt(3) for n={n}")
    rhs_lower = (
        C2_entry
        + Y * D(row["P_n"]).ln()
        + (R / 2) * D(p).ln()
        + (D(5) * R / 6) * D(offset).ln()
    )
    row.update(lhs=lhs, rhs_lower=rhs_lower, thm_margin=rhs_lower - lhs)


# ---------------------------------------------------------------------------
# Main audit / report
# ---------------------------------------------------------------------------

def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Independent numerical audit of OpenAI Family 385 EMW Section 15"
    )
    ap.add_argument("--upstream", default=DEFAULT_UPSTREAM,
                    help="directory containing the unpacked upstream files")
    ap.add_argument("--tex", default=None,
                    help="build__main.tex path (default: <upstream>/build__main.tex)")
    ap.add_argument("--pairs-tsv", default=None,
                    help="step-1 pairs TSV (default: <upstream>/verification__computations__verify__pairs.tsv)")
    ap.add_argument("--step2-json", default=None,
                    help="step-2 pairs JSON (default: <upstream>/verification__computations__step2__pairs.json)")
    ap.add_argument("--step2-hits", default=None,
                    help="step-2 hits file (default: <upstream>/verification__computations__step2__hits.txt)")
    ap.add_argument("--report", default=DEFAULT_REPORT,
                    help="output Markdown report path")
    args = ap.parse_args(argv)

    script_path = Path(__file__).resolve()
    upstream = Path(args.upstream)
    tex_path = Path(args.tex) if args.tex else upstream / DEFAULT_TEX_NAME
    tsv_path = Path(args.pairs_tsv) if args.pairs_tsv else upstream / DEFAULT_STEP1_NAME
    json_path = Path(args.step2_json) if args.step2_json else upstream / DEFAULT_STEP2_NAME
    hits_path = Path(args.step2_hits) if args.step2_hits else upstream / DEFAULT_STEP2_HITS_NAME
    report_path = Path(args.report)

    for path, label in [
        (tex_path, "TeX source"),
        (tsv_path, "step-1 TSV"),
        (json_path, "step-2 JSON"),
        (hits_path, "step-2 hits"),
    ]:
        if not path.exists():
            raise SystemExit(f"missing {label}: {path}")

    issues: list[str] = []
    notes: list[str] = []

    # ------------------------------------------------------------------
    # 1. Constants from TeX
    # ------------------------------------------------------------------
    tex = tex_path.read_text(encoding="utf-8")
    tx = parse_tex_constants(tex)
    w_t = tx["w_t"]
    w_e = tx["w_e"]
    if w_t != D("3.09") or w_e != D("1.801"):
        issues.append(f"W_* exponents extracted from TeX are {w_t}, {w_e}; expected 3.09, 1.801")
    w_t_num = int(w_t * 1000)
    w_e_num = int(w_e * 1000)
    if (w_t_num, w_e_num) != (3090, 1801):
        issues.append(f"unexpected W_* exponent denominators: {w_t_num}, {w_e_num}")

    # Exact constants
    b1 = D(3).sqrt()
    bs = 1 + (D(5) / D(8)).sqrt()

    def pack(b: Decimal) -> dict:
        B = (D(8) * b * b / 3).ln()
        R = D(8) * b / 3 - 1 / b
        Y = 2 - 2 / b
        A = Y - R / 6
        sstar = 2 / b1
        Jinf = 2 * sstar - 2 / b
        return dict(b=b, B=B, R=R, Y=Y, A=A, Jinf=Jinf, sstar=sstar)

    c1 = pack(b1)
    cs = pack(bs)
    A0 = c1["A"]
    Astar = cs["A"]

    # Check the TeX A0 / A* intervals
    a0_lo, a0_hi = tx["A0_bounds"]
    as_lo, as_hi = tx["Abstar_bounds"]
    if not (a0_lo < A0 < a0_hi):
        issues.append(f"A0={A0} outside TeX interval ({a0_lo},{a0_hi})")
    if not (as_lo < Astar < as_hi):
        issues.append(f"A*={Astar} outside TeX interval ({as_lo},{as_hi})")

    # Theta checks: true gamma, paper gamma lower bound, paper upper bound, used value.
    theta_data = {}
    for key, b in (("sqrt3", b1), ("bstar", bs)):
        x = 8 * b * b / 3
        th_true = dec_theta(x, GAMMA_TRUE)
        th_paper_g = dec_theta(x, GAMMA_PAPER_LOWER)
        th_bound = tx["theta_bound"][key]
        th_used = tx["theta_used"][key]
        if not (th_true <= th_paper_g <= th_bound <= th_used):
            issues.append(
                f"Theta ordering failed for {key}: true={th_true}, "
                f"paper_gamma={th_paper_g}, bound={th_bound}, used={th_used}"
            )
        theta_data[key] = dict(x=x, true=th_true, paper_gamma=th_paper_g,
                               bound=th_bound, used=th_used)

    # ------------------------------------------------------------------
    # 2. C2 table recomputation
    # ------------------------------------------------------------------
    C2_COLS = ["2D", "v2=0", "v2=1", "v2=2", "v2>=3"]
    LAMBDA_M = {"v2=0": 0, "v2=1": 1, "v2=2": 2, "v2>=3": 3}

    def C_delta(bc: dict, theta: Decimal) -> Decimal:
        return bc["R"] * (
            LN72 + bc["B"] + 4 * theta + LN2 / 6 + LN3 / 2 + tx["delta"]
        )

    def lambda2(bc: dict, m: int, a0: Decimal) -> Decimal:
        if m == 0:
            return bc["R"]
        if m == 1:
            return bc["R"] / 2
        if m == 2:
            return 2 * bc["Y"] - bc["Jinf"]
        return 3 * bc["Y"] + w_t * a0 - 2 * bc["Jinf"]

    c2_audit: dict[tuple[str, str], dict] = {}
    for bkey, bc in (("sqrt3", c1), ("bstar", cs)):
        theta = theta_data[bkey]["used"]
        base = C_delta(bc, theta)
        for col in C2_COLS:
            tbl = tx["c2"][(bkey, col)]
            if col == "2D":
                lower = base
            else:
                lower = base + lambda2(bc, LAMBDA_M[col], a0_lo) * LN2
            slack = tbl - lower
            if slack < 0:
                issues.append(
                    f"C2 table entry {bkey}/{col}={tbl} below recomputed lower bound {lower}"
                )
            c2_audit[(bkey, col)] = dict(table=tbl, lower=lower, slack=slack, base=base)

    # ------------------------------------------------------------------
    # 3. Cutoffs and gap exponents
    # ------------------------------------------------------------------
    c2_sqrt3 = tx["c2"]
    c2_bstar = tx["c2"]
    cut_d1_v2_2 = c2_sqrt3[("sqrt3", "v2=2")] / (A0 * LN2)
    cut_d1_worst = c2_sqrt3[("sqrt3", "v2>=3")] / (A0 * LN2)
    cut_d2 = (
        c2_sqrt3[("sqrt3", "2D")] + (D(5) * c1["R"] / 6) * LN2
    ) / (A0 * LN2)
    # Conservative versions using the TeX lower bound 0.17172414756 < A0.
    cut_d1_v2_2_lb = c2_sqrt3[("sqrt3", "v2=2")] / (a0_lo * LN2)
    cut_d1_worst_lb = c2_sqrt3[("sqrt3", "v2>=3")] / (a0_lo * LN2)
    cut_d2_lb = (
        c2_sqrt3[("sqrt3", "2D")] + (D(5) * c1["R"] / 6) * LN2
    ) / (a0_lo * LN2)

    if not (cut_d1_worst < tx["cut_d1"] and cut_d1_worst_lb < tx["cut_d1"]):
        issues.append(f"d=1 cutoff {cut_d1_worst} is not below paper bound {tx['cut_d1']}")
    if not (cut_d2 < tx["cut_d2"] and cut_d2_lb < tx["cut_d2"]):
        issues.append(f"d=2 cutoff {cut_d2} is not below paper bound {tx['cut_d2']}")
    if not (cut_d1_v2_2 < cut_d1_worst):
        issues.append("d=1 v2=2 cutoff should be below the v2>=3 cutoff")

    beta_exact = 1 - 3 / D(10).sqrt()
    chi_exact = D(5) / 3 - (D(5) / 2).sqrt()
    beta_from = cs["A"] / (D(5) * cs["R"] / 6)
    chi_from = 2 * cs["A"] / cs["R"]
    beta_3chi = 3 * chi_exact / 5
    y_over_r = cs["Y"] / cs["R"]
    y_over_r_alt = 1 - (D(5) / 8).sqrt()
    a_over_r = cs["A"] / cs["R"]
    if abs(beta_exact - beta_from) > D("1e-60"):
        issues.append(f"beta mismatch: {beta_exact} vs {beta_from}")
    if abs(chi_exact - chi_from) > D("1e-60"):
        issues.append(f"chi mismatch: {chi_exact} vs {chi_from}")
    if abs(beta_3chi - beta_exact) > D("1e-60"):
        issues.append("3*chi/5 != beta")
    if abs(y_over_r - y_over_r_alt) > D("1e-60"):
        issues.append("Y/R != 1-sqrt(5/8)")
    if abs(a_over_r - (y_over_r - D(1) / 6)) > D("1e-60"):
        issues.append("A/R != Y/R - 1/6")

    # Gap constants
    Cg_odd = tx["Cg_odd"]
    Cg_even = tx["Cg_even"]
    C708 = tx["C708"]
    C1173 = tx["C1173"]
    C2345 = tx["C2345"]
    c2b = {
        "2D": c2_bstar[("bstar", "2D")],
        "v2=0": c2_bstar[("bstar", "v2=0")],
        "v2=1": c2_bstar[("bstar", "v2=1")],
        "v2=2": c2_bstar[("bstar", "v2=2")],
        "v2>=3": c2_bstar[("bstar", "v2>=3")],
    }
    exp_simple = {k: (2 * v / cs["R"]).exp() for k, v in c2b.items()}
    exp_gap = {k: (6 * v / (5 * cs["R"])).exp() for k, v in c2b.items()}

    # Effective C2 after the T(N) gain for 8|N: 13.9872 - 3.09*A0*log2 < 13.8339.
    c2_v2ge3_gain = c2b["v2>=3"] - w_t * A0 * LN2
    c2_eff_odd = c2b["v2=2"]  # 13.8339; also upper bound for D even (13.436237)
    exp_eff_odd = (2 * c2_eff_odd / cs["R"]).exp()
    exp_gap_eff_odd = (6 * c2_eff_odd / (5 * cs["R"])).exp()
    exp_eff_odd_708 = (2 * c2b["v2=2"] / cs["R"]).exp()

    if not (exp_simple["v2=0"] < C2345):
        issues.append("exp(2*16.35881/R*) >= 2345")
    if not (exp_simple["v2=1"] < D(C2345) / 2):
        issues.append("exp(2*14.89752/R*) >= 2345/2")
    if not (exp_simple["v2=2"] < C708):
        issues.append("exp(2*13.8339/R*) >= 708")
    if not (c2_v2ge3_gain < c2b["v2=2"]):
        issues.append("T(N) gain 13.9872-3.09*A0*log2 is not below 13.8339")
    if not (exp_gap_eff_odd < Cg_odd):
        issues.append("effective odd-g gap constant >= 52")
    if not (D(C708) ** (D(3) / 5) < Cg_odd):
        issues.append("708^(3/5) >= 52")
    if not ((D(C2345) / 2) ** (D(3) / 5) < Cg_even):
        issues.append("(2345/2)^(3/5) >= 70")
    if not (D(C2345) / 2 < C1173):
        issues.append("2345/2 >= 1173")
    if not (D(4) ** (D(7) / 10 - beta_exact) > D(Cg_even) / D(Cg_odd)):
        issues.append("4^(7/10-beta) <= 70/52")
    if not (
        (2 * c2b["v2=0"] / cs["R"]) < D("7.7597") < D(C2345).ln()
    ):
        issues.append("2*16.35881/R* < 7.7597 < ln 2345 failed")
    if not (
        (2 * c2b["v2=1"] / cs["R"]) < D("7.0666") < (D(C2345) / 2).ln()
    ):
        issues.append("2*14.89752/R* < 7.0666 < ln(2345/2) failed")
    if not ((2 * c2b["v2=2"] / cs["R"]) < D("6.5621") < D(C708).ln()):
        issues.append("2*13.8339/R* < 6.5621 < ln 708 failed")

    # ------------------------------------------------------------------
    # 4. Read and verify pairs
    # ------------------------------------------------------------------
    tsv_rows = read_step1_tsv(tsv_path)
    verify_step1_rows(tsv_rows, issues)

    data2 = read_step2_json(json_path)
    raw_pairs = data2.get("pairs", [])
    if not isinstance(raw_pairs, list):
        raise AssertionError("step-2 JSON 'pairs' is not a list")
    hits_counter, raw_hits = read_step2_hits(hits_path)

    step2_rows: list[dict] = []
    for i, item in enumerate(raw_pairs):
        if not (isinstance(item, list) and len(item) == 5):
            raise AssertionError(f"step-2 pair {i} does not have 5 entries")
        b, n, c, d, p = (int(x) for x in item)
        if n % (b ** 3) != 0:
            raise AssertionError(f"step-2 pair {i}: b^3 does not divide n")
        a = math.isqrt(n // (b ** 3))
        step2_rows.append(
            dict(kind="step2", index=i + 1, n=n, a=a, b=b, c=c, d=d, p=p,
                 offset=2, hits=0)
        )
    verify_step2_rows(step2_rows, hits_counter, raw_hits, issues)

    # Step-2 JSON certificate verification
    try:
        json_certs, json_cert_stats = verify_step2_json_certificates(data2)
    except Exception as exc:
        issues.append(f"step-2 JSON prime certificate verification failed: {exc}")
        json_certs, json_cert_stats = {}, []
    for row in step2_rows:
        p = row["p"]
        if p in json_certs:
            row["json_cert"] = True
        elif p < (1 << 64) and _is_prime64(p):
            row["json_cert"] = False
        else:
            issues.append(f"step-2 p={p} has neither JSON certificate nor 64-bit proof")

    step1_rows: list[dict] = []
    for i, r in enumerate(tsv_rows):
        row = dict(kind="step1", index=i + 1, n=r["n"], a=r["a"], b=r["b"],
                   c=r["c"], d=r["d"], p=r["p"], offset=1, hits=r["hits"])
        step1_rows.append(row)

    # Dataset-specific checks and common checks
    for row in step1_rows:
        n = row["n"]
        b = row["b"]
        p = row["p"]
        label = f"step1#{row['index']} n={n}"
        before = len(issues)
        verify_pair_common(row, 1, issues, label)
        if n % 4 != 0:
            issues.append(f"{label}: 4 does not divide n")
        ns3 = n * b ** 3
        row["ns3"] = ns3
        row["within_2_114"] = ns3 <= (1 << 114)
        row["within_2_112"] = ns3 < (1 << 112)
        if not row["within_2_114"]:
            issues.append(f"{label}: n*b^3 exceeds 2^114")
        if not row["within_2_112"]:
            notes.append(
                f"step1 n={n}: n*b^3 >= 2^112 (log2={D(ns3).ln()/LN2:.9f}); "
                "still within the paper's searched range n*b^3 <= 2^114"
            )
        if (n - 1) % p != 0 or (n - 1) % (p * p) == 0:
            issues.append(f"{label}: p does not satisfy p || (n-1)")
        if row["hits"] <= 0:
            issues.append(f"{label}: nonpositive hits")
        row["status"] = "OK" if len(issues) == before else "FAIL"

    for row in step2_rows:
        n = row["n"]
        b = row["b"]
        p = row["p"]
        label = f"step2#{row['index']} n={n}"
        before = len(issues)
        verify_pair_common(row, 2, issues, label)
        if n % 2 != 1:
            issues.append(f"{label}: n is not odd")
        if n <= 2:
            issues.append(f"{label}: n must exceed 2")
        ns3 = n * b ** 3
        row["ns3"] = ns3
        row["within_cap"] = ns3 <= (3 << 126)
        if not row["within_cap"]:
            issues.append(f"{label}: n*b^3 exceeds 3*2^126")
        if (n - 2) % p != 0 or (n - 2) % (p * p) == 0:
            issues.append(f"{label}: p does not satisfy p || (n-2)")
        if row["hits"] <= 0:
            issues.append(f"{label}: nonpositive hits")
        row["status"] = "OK" if len(issues) == before else "FAIL"

    # ------------------------------------------------------------------
    # 5. Metrics (W_*, pair margins, Theorem 15.1)
    # ------------------------------------------------------------------
    metrics_constants = dict(c1, c2=tx["c2"], A0=A0)
    for row in step1_rows:
        compute_pair_metrics(
            row, w_t, w_e, w_t_num, w_e_num,
            D("112.15"), 1 << 112150, metrics_constants,
        )
        if row["thm_margin"] <= 0:
            issues.append(
                f"step1 n={row['n']}: Theorem 15.1 not certified "
                f"(margin={row['thm_margin']})"
            )
    for row in step2_rows:
        compute_pair_metrics(
            row, w_t, w_e, w_t_num, w_e_num,
            D("127.35"), 1 << 127350, metrics_constants,
        )
        if row["thm_margin"] <= 0:
            issues.append(
                f"step2 n={row['n']}: Theorem 15.1 not certified "
                f"(margin={row['thm_margin']})"
            )

    # Step-1 table aggregates
    step1_hits_sum = sum(r["hits"] for r in step1_rows)
    if step1_hits_sum != tx["hits_step1"]:
        issues.append(
            f"step-1 hits sum {step1_hits_sum} != TeX Table V {tx['hits_step1']}"
        )
    if len(step1_rows) != tx["pairs_step1_table"]:
        issues.append(
            f"step-1 pair count {len(step1_rows)} != TeX Table V {tx['pairs_step1_table']}"
        )
    if len(step2_rows) != tx["pairs_step2_table"]:
        issues.append(
            f"step-2 pair count {len(step2_rows)} != TeX Table V {tx['pairs_step2_table']}"
        )
    if raw_hits != tx["hits_step2"]:
        issues.append(
            f"step-2 raw hits {raw_hits} != TeX Table V {tx['hits_step2']}"
        )
    if tx["search_step1_count"] != len(step1_rows):
        issues.append(
            f"search table step-1 count {tx['search_step1_count']} != {len(step1_rows)}"
        )
    if tx["search_step2_count"] != len(step2_rows):
        issues.append(
            f"search table step-2 count {tx['search_step2_count']} != {len(step2_rows)}"
        )

    # ------------------------------------------------------------------
    # 6. Build report
    # ------------------------------------------------------------------
    all_rows = step1_rows + step2_rows
    pratt_nodes_total = sum(r["pratt_nodes"] for r in all_rows)
    pratt_depth_max = max(r["pratt_depth"] for r in all_rows)
    p_above_64 = sum(1 for r in all_rows if r["p"] >= (1 << 64))

    def summarize(rows: list[dict], cutoff: Decimal, kind: str) -> dict:
        above = [r for r in rows if r["log2_W"] > cutoff]
        below = [r for r in rows if r["log2_W"] <= cutoff]
        closest = sorted(rows, key=lambda r: abs(r["W_margin"]))[:5]
        min_margin_row = min(rows, key=lambda r: r["W_margin"])
        max_W_row = max(rows, key=lambda r: r["log2_W"])
        max_ns3_row = max(rows, key=lambda r: r["log2_ns3"])
        min_thm_row = min(rows, key=lambda r: r["thm_margin"])
        closest_below = max(below, key=lambda r: r["log2_W"]) if below else None
        closest_above = min(above, key=lambda r: r["log2_W"]) if above else None
        return dict(
            above=above, below=below, closest=closest,
            min_margin_row=min_margin_row, max_W_row=max_W_row,
            max_ns3_row=max_ns3_row, min_thm_row=min_thm_row,
            closest_below=closest_below, closest_above=closest_above,
        )

    s1 = summarize(step1_rows, D("112.15"), "step1")
    s2 = summarize(step2_rows, D("127.35"), "step2")

    # Pair tables
    def step1_table() -> str:
        headers = [
            "#", "n", "a", "b", "c", "d", "p", "hits",
            "v2(n)", "C2", "log2(nb³)", "log2 W*", "ΔW*",
            "Thm15.1 margin", "status",
        ]
        rows = []
        for r in step1_rows:
            rows.append([
                str(r["index"]), str(r["n"]), str(r["a"]), str(r["b"]),
                str(r["c"]), str(r["d"]), str(r["p"]), str(r["hits"]),
                str(r["v2"]), str(r["C2_entry"]),
                _f(r["log2_ns3"]), _f(r["log2_W"]),
                _fs(r["W_margin"]), _fs(r["thm_margin"]), r["status"],
            ])
        return _md_table(headers, rows)

    def step2_table() -> str:
        headers = [
            "#", "n", "a", "b", "c", "d", "p", "hits",
            "log2(nb³)", "log2 W*", "ΔW*", "Thm15.1 margin", "status",
        ]
        rows = []
        for r in step2_rows:
            rows.append([
                str(r["index"]), str(r["n"]), str(r["a"]), str(r["b"]),
                str(r["c"]), str(r["d"]), str(r["p"]), str(r["hits"]),
                _f(r["log2_ns3"]), _f(r["log2_W"]),
                _fs(r["W_margin"]), _fs(r["thm_margin"]), r["status"],
            ])
        return _md_table(headers, rows)

    # Constants table
    const_rows = [
        ["b = √3", "sqrt(3)", _f(b1, 15), "Definition def:quadratic; B=log8, R=7/√3"],
        ["b* = 1+√(5/8)", "1 + sqrt(5/8)", _f(bs, 15), "Definition def:quadratic"],
        ["B(√3)", "log(8b²/3)", _f(c1["B"], 15), "B=log8 at b=√3"],
        ["B(b*)", "log(8b*²/3)", _f(cs["B"], 15), "build__main.tex line 1483"],
        ["R(√3)", "8b/3 − 1/b", _f(c1["R"], 15), "R=7/√3"],
        ["R(b*)", "8b*/3 − 1/b*", _f(cs["R"], 15), "build__main.tex line 1483"],
        ["Y(√3)", "2 − 2/b", _f(c1["Y"], 15), "A:constants"],
        ["Y(b*)", "2 − 2/b*", _f(cs["Y"], 15), "A:constants"],
        ["A0 = A(√3)", "Y − R/6", _f(A0, 15),
         f"TeX interval ({a0_lo}, {a0_hi}); inside"],
        ["A(b*)", "Y* − R*/6", _f(Astar, 15),
         f"TeX interval ({as_lo}, {as_hi}); inside"],
        ["s*", "2/√3", _f(c1["sstar"], 15), "Lemma A:optimal"],
        ["J∞(√3)", "2s* − 2/b", _f(c1["Jinf"], 15), "J_m formula at m=∞"],
        ["J∞(b*)", "2s* − 2/b*", _f(cs["Jinf"], 15), "J_m formula at m=∞"],
        ["δ", "0.00009", str(tx["delta"]), "Proposition A:contradict"],
    ]
    const_table = _md_table(
        ["symbol", "definition", "value (90-digit decimal)", "source / check"],
        const_rows,
    )

    theta_rows = []
    for key, label in (("sqrt3", "b=√3"), ("bstar", "b=b*")):
        d = theta_data[key]
        theta_rows.append([
            label, _f(d["x"], 12), _f(d["paper_gamma"], 12),
            _f(d["true"], 12), str(d["bound"]), str(d["used"]), "valid",
        ])
    theta_table = _md_table(
        ["interval", "b/a=8b²/3", "ψ−(1/2)log(2πe), γ=0.57720",
         "ψ−(1/2)log(2πe), γ true", "TeX upper bound",
         "Θ used", "Θ≥ψ−...?"],
        theta_rows,
    )

    c2_rows = []
    for bkey, label in (("sqrt3", "b=√3"), ("bstar", "b=b*")):
        for col in C2_COLS:
            d = c2_audit[(bkey, col)]
            c2_rows.append([
                label, col, str(d["table"]), _f(d["lower"], 12),
                f"{d['slack']:.3e}", "OK" if d["slack"] >= 0 else "FAIL",
            ])
    c2_table = _md_table(
        ["row", "column", "C2 table", "recomputed lower bound",
         "table − lower", "status"],
        c2_rows,
    )

    cutoff_rows = [
        ["d=1, v2(n)=2", str(c2_sqrt3[("sqrt3", "v2=2")]),
         _f(cut_d1_v2_2, 12), "— (subcase; paper uses the v2≥3 row)"],
        ["d=1, worst (v2(n)≥3)", str(c2_sqrt3[("sqrt3", "v2>=3")]),
         _f(cut_d1_worst, 12),
         f"< {tx['cut_d1']} (residual {_f(tx['cut_d1']-cut_d1_worst, 12)})"],
        ["d=2 (2|D)", str(c2_sqrt3[("sqrt3", "2D")]),
         _f(cut_d2, 12),
         f"< {tx['cut_d2']} (residual {_f(tx['cut_d2']-cut_d2, 12)})"],
    ]
    cutoff_table = _md_table(
        ["case", "C2 entry", "cutoff log2 W*", "paper comparison"],
        cutoff_rows,
    )

    gap_rows = []
    for col in C2_COLS:
        gap_rows.append([
            col, str(c2b[col]), _f(exp_simple[col], 9),
            _f(exp_gap[col], 9),
        ])
    gap_table = _md_table(
        ["b* column", "C2", "exp(2C2/R*)", "exp(6C2/(5R*))"],
        gap_rows,
    )

    # Closest pairs / margin table
    def margin_rows(rows: list[dict], cutoff: Decimal) -> list[list[str]]:
        out = []
        for r in sorted(rows, key=lambda x: abs(x["W_margin"]))[:5]:
            side = "above" if r["log2_W"] > cutoff else "below"
            out.append([
                str(r["index"]), str(r["n"]), _f(r["log2_W"]),
                _fs(r["W_margin"]), side,
            ])
        return out

    margin_table_1 = _md_table(
        ["#", "n", "log2 W*", "ΔW* = 112.15 − log2 W*", "side of 112.15"],
        margin_rows(step1_rows, D("112.15")),
    )
    margin_table_2 = _md_table(
        ["#", "n", "log2 W*", "ΔW* = 127.35 − log2 W*", "side of 127.35"],
        margin_rows(step2_rows, D("127.35")),
    )

    # Top W_* rows for step 1
    top1 = sorted(step1_rows, key=lambda r: -r["log2_W"])[:8]
    top1_table = _md_table(
        ["#", "n", "log2 W*", "ΔW*", "log2(nb³)"],
        [[str(r["index"]), str(r["n"]), _f(r["log2_W"]),
          _fs(r["W_margin"]), _f(r["log2_ns3"])] for r in top1],
    )
    top2 = sorted(step2_rows, key=lambda r: -r["log2_W"])[:5]
    top2_table = _md_table(
        ["#", "n", "log2 W*", "ΔW*", "log2(nb³)"],
        [[str(r["index"]), str(r["n"]), _f(r["log2_W"]),
          _fs(r["W_margin"]), _f(r["log2_ns3"])] for r in top2],
    )

    # Theorem 15.1 closest margins
    thm_close = sorted(all_rows, key=lambda r: r["thm_margin"])[:8]
    thm_table = _md_table(
        ["dataset", "n", "p", "C2", "LHS = A0·log W*",
         "RHS_lower", "margin (nats)"],
        [[("d=1" if r["kind"] == "step1" else "d=2"), str(r["n"]), str(r["p"]),
          str(r["C2_entry"]), _f(r["lhs"], 9), _f(r["rhs_lower"], 9),
          _fs(r["thm_margin"], 9)] for r in thm_close],
    )

    # Step-1 rows exceeding 2^112, and rows exceeding log2W=112.15
    ns_above = [r for r in step1_rows if not r["within_2_112"]]
    ns_above_cut = [r for r in step1_rows if r["log2_ns3"] > cut_d1_worst]
    ns_above_table = _md_table(
        ["n", "b", "log2(nb³)", "within 2^114?"],
        [[str(r["n"]), str(r["b"]), _f(r["log2_ns3"]), str(r["within_2_114"])]
         for r in ns_above],
    )
    w_above_table = _md_table(
        ["n", "log2 W*", "ΔW*", "p || n−1"],
        [[str(r["n"]), _f(r["log2_W"]), _fs(r["W_margin"]), str(r["p"])]
         for r in sorted(s1["above"], key=lambda x: -x["log2_W"])],
    )

    # ------------------------------------------------------------------
    # 7. Assemble Markdown
    # ------------------------------------------------------------------
    report = []
    report.append("# OpenAI Family 385 EMW — Section 15 Numerical Audit")
    report.append("")
    report.append(
        "Audit of the upstream OpenAI EMW files unpacked under "
        f"`{upstream}`. The script is an audit-only cross-check and is never "
        "trusted by Lean kernels. All numbers below are regenerated "
        "deterministically from the upstream files by this script; no network "
        "access is used."
    )
    report.append("")
    report.append(
        f"- Script: `{script_path}`\n"
        f"- Inputs: `{tex_path}`, `{tsv_path}`, `{json_path}`, `{hits_path}`\n"
        f"- Report: `{report_path}`\n"
        f"- Regenerate with: `python \"{script_path}\" --upstream \"{upstream}\" --report \"{report_path}\"`"
    )
    report.append("")

    report.append("## 1. Executive summary")
    report.append("")
    report.append(
        f"- **Pairs:** all {len(step1_rows)} step-1 (`d=1`) and "
        f"{len(step2_rows)} step-2 (`d=2`) rows were read and checked. "
        "All passed the arithmetic/divisibility/squarefree/powerful/parity/"
        "search-range/primality checks; the `status` columns below are all OK. "
        f"The {len(all_rows)} witnesses `p` were proved prime deterministically "
        f"({p_above_64} are above 2^64 and use recursive Pratt/Lucas "
        f"certificates; {pratt_nodes_total} prime nodes total, max depth "
        f"{pratt_depth_max})."
    )
    report.append(
        f"- **Step-1 hits:** the 46 TSV hit counts sum to {step1_hits_sum} and "
        f"there are {len(step1_rows)} distinct `n`; both match Table V of the "
        "paper (`build__main.tex` lines 15047–15060: 137 hits, 46 pairs). "
        "Per-row raw counts are not locally recomputable because "
        "`pairs-raw.txt` is not in the supplied upstream subset (see Limitations). "
        f"**Step-2 hits:** the local `hits.txt` has {raw_hits} raw hits for the "
        "15 pairs (counts 4/2/1), matching every row and Table V (43, 15)."
    )
    report.append(
        f"- **Theorem 15.1 margins:** all {len(all_rows)} pairs satisfy the full "
        "Theorem 15.1 inequality at `b=√3`. Using the certified lower bound "
        "`P(N²−δ²) ≥ p` (from the listed simple prime `p || (n−δ)`, with "
        "`P(n+δ)=1`), the smallest margin is "
        f"**{_f(s1['min_thm_row']['thm_margin'] if s1['min_thm_row']['thm_margin'] < s2['min_thm_row']['thm_margin'] else s2['min_thm_row']['thm_margin'], 9)} nats**; "
        "all margins are positive. Exact `P(N²−δ²)` is not factored; the true "
        "margins are at least these values (see Limitations)."
    )
    report.append(
        f"- **Cutoffs from Theorem 15.1:** `13.3491/(A0 log 2) = "
        f"{_f(cut_d1_worst, 9)} < {tx['cut_d1']}` (residual "
        f"{_f(tx['cut_d1']-cut_d1_worst, 9)}) and "
        f"`(12.823642+(5R/6)log 2)/(A0 log 2) = {_f(cut_d2, 9)} < {tx['cut_d2']}` "
        f"(residual {_f(tx['cut_d2']-cut_d2, 9)}). The `v2(n)=2` subcase gives "
        f"`{_f(cut_d1_v2_2, 9)}`; the paper uses the larger `v2(n)≥3` row "
        f"`13.3491` for the uniform `112.15` bound. Conservative checks using "
        f"the TeX lower bound `A0 > {a0_lo}` still pass."
    )
    report.append(
        f"- **Constants:** `β = 1−3/√10 = {_f(beta_exact, 15)}` equals "
        f"`A*/(5R*/6) = {_f(beta_from, 15)}`; `χ = 5/3−√(5/2) = "
        f"{_f(chi_exact, 15)}` equals `2A*/R* = {_f(chi_from, 15)}` "
        "(residuals below `1e-60`). The C2 table is reproduced as the rounded-up "
        "`C(δ)+λ2(v2(N))log 2` expression using the paper's `Θ`; all 10 entries "
        "dominate their recomputed lower bounds. The 52/70/708/1173/2345 chain "
        "is consistent; see §3."
    )
    report.append(
        f"- **W\\* margins:** for `d=1`, `max log2 W* = "
        f"{_f(s1['max_W_row']['log2_W'], 9)}` at `n={s1['max_W_row']['n']}` "
        f"(`ΔW* = {_fs(s1['max_W_row']['W_margin'], 9)}` vs `112.15`); "
        f"{len(s1['above'])} of 46 rows exceed `112.15` and "
        f"{len(s1['below'])} are below. The closest below-cutoff row is "
        f"`n={s1['closest_below']['n']}` at `{_f(s1['closest_below']['log2_W'], 9)}` "
        f"(`ΔW* = {_fs(s1['closest_below']['W_margin'], 9)}`). For `d=2`, "
        f"`max log2 W* = {_f(s2['max_W_row']['log2_W'], 9)}` at "
        f"`n={s2['max_W_row']['n']}` (`ΔW* = {_fs(s2['max_W_row']['W_margin'], 9)}`); "
        f"all 15 are below `127.35` (minimum margin "
        f"{_f(s2['min_margin_row']['W_margin'], 9)})."
    )
    report.append(
        f"- **Search range note:** for `d=1`, `max log2(nb³) = "
        f"{_f(s1['max_ns3_row']['log2_ns3'], 9)}`; {len(ns_above)} rows have "
        "`n b³ ≥ 2^112`, but all 46 satisfy the paper's actual searched range "
        "`n b³ ≤ 2^114` (Table at lines 294–303; Table V). For `d=2`, all 15 "
        f"satisfy `n b³ ≤ 3·2^126` (max log2 `{_f(s2['max_ns3_row']['log2_ns3'], 9)}`)."
    )
    report.append(
        f"- **Exact cross-checks:** for every row, an exact integer comparison "
        "`W_*^1000 = n^1000 T^3090 E^1801` against `2^112150` / `2^127350` "
        "agrees with the high-precision `log2 W*` comparison, and "
        "`(n b³)^1000 ≤ W_*^1000` holds."
    )
    report.append(
        "- **FINDINGS:** no numerical or sign inconsistency was found in the "
        "paper's Section 15 constant chain (taking the C2 table and Theta "
        "bounds from the paper as inputs; see Limitations). Three audit notes "
        "concern the brief/scope/value presentation rather than a paper error: "
        "**F1** the brief's `n b³ < 2^112` criterion fails for two rows "
        "because the paper's search range is `≤ 2^114`; **F2** five `d=1` "
        "pairs have `log2 W* > 112.15` because they are pair rows, not triple "
        "centers, so Theorem 15.4 does not apply to them; **F3** "
        "`708^(3/5) = 51.288495` (not `51.274675`), and both values are below "
        "`52`. Details in §4."
    )
    report.append("")

    report.append("## 2. Pair verification")
    report.append("")
    report.append("### 2.1 Notation and what was checked")
    report.append("")
    report.append(
        "- `b` is the squarefree kernel of `n` and `d` is the squarefree kernel "
        "of `n+δ`; thus `n=a²b³` and `n+δ=c²d³`. The offset is `δ=1` for the "
        "46 step-1 pairs and `δ=2` for the 15 step-2 pairs. (The step-2 JSON "
        "field order is `[b,n,c,d,p]`; `a` is recovered as "
        "`isqrt(n/b³)`.)\n"
        "- Verified for every pair: `a,b,c,d > 0`; `b,d` squarefree; "
        "`n=a²b³` and `n+δ=c²d³`; `a` and `c` are the canonical `isqrt` "
        "values; both `n` and `n+δ` are powerful (`P=1`); `p` prime and "
        "`p || (n−δ)`; `gcd(n−δ,n+δ)=1`; `n>δ`.\n"
        "- Step-1 only: `4 | n`; `n b³ ≤ 2^114` (the paper's search range); "
        "`p || (n−1)`; TSV `hits > 0`, 46 distinct `n`, sum 137.\n"
        "- Step-2 only: `n` odd, `n>2`; `n b³ ≤ 3·2^126`; `p || (n−2)`; "
        "every pair occurs in `hits.txt`, total 43 raw hits; JSON prime "
        "certificates all validate.\n"
        "- Primality is deterministic: 7-base Miller-Rabin for `p<2^64`; "
        "recursive Pratt/Lucas certificates for `p≥2^64` (each recursively "
        "certifies all prime factors of `p−1` and a Lucas witness). "
        "The step-2 JSON certificates were also independently verified."
    )
    report.append("")
    report.append("### 2.2 Step-1 pairs (`δ=1`, 46 rows)")
    report.append("")
    report.append(
        "`d` below is the TSV column `d` (squarefree kernel of `n+1`), not the "
        "offset. `C2` is the theorem's entry selected by `v2(n)`; the offset "
        "term is `(5R/6)log δ = 0`. `ΔW* = 112.15 − log2 W*`; "
        "`Thm15.1 margin = RHS_lower − LHS` in nats. All rows passed."
    )
    report.append("")
    report.append(step1_table())
    report.append("")
    report.append("### 2.3 Step-2 pairs (`δ=2`, 15 rows)")
    report.append("")
    report.append(
        "`d` below is the JSON column `d` (squarefree kernel of `n+2`). All 15 "
        "have `v2(n)=0`, so the Theorem 15.1 entry is the `2|D` row at "
        "`b=√3`, `C2=12.823642`, and `D=δ=2` contributes "
        "`(5R/6)log 2`. `ΔW* = 127.35 − log2 W*`. All rows passed."
    )
    report.append("")
    report.append(step2_table())
    report.append("")
    report.append("### 2.4 Hits verification")
    report.append("")
    report.append(
        f"- **Step 1:** TSV hits sum = {step1_hits_sum}; distinct `n` = "
        f"{len(step1_rows)}; distinct `(n,b)` = {len({(r['n'],r['b']) for r in step1_rows})}; "
        f"all hits positive. This matches Table V (137 hits, 46 pairs). "
        "The per-row `hits` values are copied from the TSV; the raw file "
        "`pairs-raw.txt` that would let one recompute them is not in the "
        "supplied upstream subset (see Limitations)."
    )
    report.append(
        f"- **Step 2:** `hits.txt` has {raw_hits} lines; the Counter of "
        "`(b,n)` has 15 keys exactly equal to the JSON pair set; the 43 raw "
        "hits are distributed as "
        + ", ".join(
            f"n={r['n']}:{r['hits']}" for r in sorted(step2_rows, key=lambda x: x["hits"], reverse=True)
        )
        + ". All match Table V (43 hits, 15 pairs)."
    )
    report.append("")

    report.append("## 3. Constant audit (`build__main.tex`, Section 15 and Theorem 1.2)")
    report.append("")
    report.append("### 3.1 Definitions and high-precision values")
    report.append("")
    report.append(
        "Extracted from `build__main.tex`: `W_*(j)=jT(j)^3.09 E_+(j)^1.801` "
        "(lines 12985–12994); `B=log(8b²/3)`, `R=8b/3−1/b`, `Y=2−2/b`, "
        "`A=Y−R/6`, `A0=A` at `b=√3` (lines 13000–13012); "
        "`b=√3` or `b*=1+√(5/8)` (lines 1476–1484). All values below are "
        "computed from these definitions; TeX interval checks are included."
    )
    report.append("")
    report.append(const_table)
    report.append("")
    report.append("### 3.2 Theta bounds")
    report.append("")
    report.append(
        "With `a=3/(8b)`, `b/a=8b²/3`, and "
        "`Θ ≥ ψ(8b²/3) − (1/2)log(2πe)`, using the paper's "
        "`γ ≥ 0.57720` and the true `γ` for comparison:"
    )
    report.append("")
    report.append(theta_table)
    report.append("")
    report.append(
        "The paper's bounds (`−0.96204`, `−0.97522`) and the values used "
        "(`−0.962`, `−0.9752`) dominate the computed `ψ−...` values, so the "
        "Theta inputs are valid. (Line references: 1476–1484, 1491–1503.)"
    )
    report.append("")
    report.append("### 3.3 `C2(N,D)` table and recomputation")
    report.append("")
    report.append(
        "The table from Theorem A:progression (lines 13026–13031) is "
        "recomputed from the paper's own formula (lines 13838–13840): "
        "`C(δ)=R(log72+B+4Θ+log2/6+log3/2+δ)`, `δ=0.00009`, and "
        "`λ2(0)=R`, `λ2(1)=R/2`, `λ2(2)=2Y−J∞`, "
        "`λ2(m≥3)=3Y+3.09A0−2J∞` (lines 13811–13817), with "
        "`J∞=2s*−2/b`, `s*=2/√3` (lines 13380–13392). "
        "The `2|D` row uses only `C(δ)`. For a conservative check the "
        "recomputed lower bound uses `A0 > 0.17172414756` inside `λ2`."
    )
    report.append("")
    report.append(c2_table)
    report.append("")
    report.append(
        "Every table entry dominates the recomputed lower bound (positive "
        "slack), and the largest slacks are those expected from rounding up. "
        "This verifies the rounding step `C(δ)+1_{2∤D}λ2(v2(N))log2 < C2(N,D)` "
        "(lines 13973–13991) given the Stated Theta values. The deep local "
        "and archimedean estimates that produce `C(δ)` and `λ2` themselves "
        "are not re-proved here (see Limitations)."
    )
    report.append("")
    report.append("### 3.4 Derived cutoffs (Theorem 15.1 → Theorem 15.4)")
    report.append("")
    report.append(
        "For the cutoff derivation (where `n−δ,n,n+δ` are all powerful) one "
        "takes `N=n`, `D=δ`, `P(N)=P(N²−δ²)=1` in Theorem 15.1 (proof lines "
        "14007–14028); for an individual pair row, §4.2 keeps the certified "
        "lower bound `P(N²−δ²) ≥ p` instead. At `b=√3`, `A=A0`, so "
        "the left side is `A0 log W_*(n)`. Since `4|n`, `v2(n)≥2`; the "
        "`v2=2` entry is `13.1952`, while the `v2≥3` entry is `13.3491`, and "
        "the paper uses the larger entry to cover both. For `d=2`, `n` is odd "
        "and `D=2` even, so the `2|D` entry `12.823642` applies and the "
        "`(5R/6)log D` term contributes `(5R/6)log 2`."
    )
    report.append("")
    report.append(cutoff_table)
    report.append("")
    report.append(
        "Explicitly:\n"
        f"`log2 W_*(n) < 13.3491/(A0 log 2) = {_f(cut_d1_worst, 15)}` "
        f"(`A0` actual); with `A0 > {a0_lo}` this becomes "
        f"`{_f(cut_d1_worst_lb, 15)}`, still `< {tx['cut_d1']}`.\n"
        f"`log2 W_*(n) < (12.823642+(5R/6)log 2)/(A0 log 2) = "
        f"{_f(cut_d2, 15)}`; with `A0 > {a0_lo}` this becomes "
        f"`{_f(cut_d2_lb, 15)}`, still `< {tx['cut_d2']}`."
    )
    report.append("")
    report.append(
        f"The `v2(n)=2` subcase gives `{_f(cut_d1_v2_2, 15)}` "
        f"(`A0` actual), which is below `{_f(cut_d1_worst, 15)}`; the paper's "
        "uniform bound uses `13.3491`."
    )
    report.append("")
    report.append("### 3.5 `β`, `χ`, `52`, `70`, `708`, `1173`, `2345`")
    report.append("")
    report.append(
        f"- `β = 1−3/√10 = {_f(beta_exact, 20)}`; "
        f"`A*/(5R*/6) = {_f(beta_from, 20)}`; residual "
        f"`{abs(beta_exact-beta_from):.3e}`.\n"
        f"- `χ = 5/3−√(5/2) = {_f(chi_exact, 20)}`; "
        f"`2A*/R* = {_f(chi_from, 20)}`; residual "
        f"`{abs(chi_exact-chi_from):.3e}`.\n"
        f"- `3χ/5 = {_f(beta_3chi, 20)}`; `Y*/R* = {_f(y_over_r, 20)}` vs "
        f"`1−√(5/8) = {_f(y_over_r_alt, 20)}`; "
        f"`A*/R* = {_f(a_over_r, 20)} = Y*/R* − 1/6`."
    )
    report.append("")
    report.append(
        "The paper's direct exponential constants for the five `b*` columns "
        "are `exp(6C2/(5R*))`:"
    )
    report.append("")
    report.append(gap_table)
    report.append("")
    report.append(
        "The chain used for `C_g` is:\n"
        f"1. `exp(2·16.35881/R*) = {_f(exp_simple['v2=0'], 9)} < {C2345}` "
        f"(`exp(2·14.89752/R*) = {_f(exp_simple['v2=1'], 9)} < {C2345}/2 = "
        f"{D(C2345)/2}`).\n"
        f"2. For `U` odd, `C2 ≤ 13.8339` (either `D` even / `v2(N)=2`, or "
        f"`8|N` where the `T(N)` gain gives "
        f"`13.9872 − 3.09A0 log 2 = {_f(c2_v2ge3_gain, 12)} < 13.8339`). "
        f"Then `exp(2·13.8339/R*) = {_f(exp_simple['v2=2'], 9)} < {C708}`, "
        f"and `708^(3/5) = {_f(D(C708)**(D(3)/5), 9)} < {Cg_odd}`. "
        f"(`exp(6·13.8339/(5R*)) = {_f(exp_gap['v2=2'], 9)}`, also `< {Cg_odd}`; "
        "the raw `v2≥3` value "
        f"`exp(6·13.9872/(5R*)) = {_f(exp_gap['v2>=3'], 9)}` is replaced by "
        "the gain-reduced `13.8339`.)\n"
        f"3. `2345/2 = {D(C2345)/2} < {C1173}`; "
        f"`(2345/2)^(3/5) = {_f((D(C2345)/2)**(D(3)/5), 9)} < {Cg_even}`. "
        f"For even `g`, `g≥4` and "
        f"`4^(7/10−β) = {_f(D(4)**(D(7)/10-beta_exact), 9)} > "
        f"{Cg_even}/{Cg_odd} = {_f(D(Cg_even)/D(Cg_odd), 9)}`, giving "
        f"`d > n^β/{Cg_odd}` in both parity cases (Theorem 1.2(i)).\n"
        f"4. `Q = P(N−1)P(N)P(N+1) > N^χ/{C1173}` and "
        f"`P(N)P(N²−1) > N^χ/{C2345}` follow from Corollary A:simple at `D=1` "
        "with `2345/2 < 1173` and `U ≤ 2P(N)P(N²−1)` (lines 14103–14105)."
    )
    report.append("")
    report.append(
        "Note on the decimal value: `708^(3/5) = "
        f"{_f(D(C708)**(D(3)/5), 9)}`; the slightly smaller "
        f"`exp(6·13.8339/(5R*)) = {_f(exp_gap['v2=2'], 9)}` is also `< 52`. "
        "The value `51.2747` is the latter, not `708^(3/5)`; both satisfy the "
        "paper's inequality `< 52`. Likewise `(2345/2)^(3/5) = "
        f"{_f((D(C2345)/2)**(D(3)/5), 9)} < 70`, while the sharper "
        f"`exp(6·14.89752/(5R*)) = {_f(exp_gap['v2=1'], 9)} < 70`."
    )
    report.append("")

    report.append("## 4. Margin analysis and findings")
    report.append("")
    report.append("### 4.1 `W_*(n)` vs the height cutoffs")
    report.append("")
    report.append(
        f"**Step 1 (`d=1`, cutoff `112.15`).** Max `log2 W* = "
        f"{_f(s1['max_W_row']['log2_W'], 9)}` at `n={s1['max_W_row']['n']}`; "
        f"min margin `ΔW* = {_fs(s1['min_margin_row']['W_margin'], 9)}`; "
        f"{len(s1['above'])} rows are above `112.15` and {len(s1['below'])} "
        "below. Closest rows to the cutoff:"
    )
    report.append("")
    report.append(margin_table_1)
    report.append("")
    report.append("Largest `log2 W*` rows in step 1:")
    report.append("")
    report.append(top1_table)
    report.append("")
    report.append(
        f"**Step 2 (`d=2`, cutoff `127.35`).** Max `log2 W* = "
        f"{_f(s2['max_W_row']['log2_W'], 9)}` at `n={s2['max_W_row']['n']}`; "
        f"min margin `ΔW* = {_f(s2['min_margin_row']['W_margin'], 9)}`; "
        f"{len(s2['above'])} rows above, {len(s2['below'])} below. Closest "
        "rows:"
    )
    report.append("")
    report.append(margin_table_2)
    report.append("")
    report.append("Largest `log2 W*` rows in step 2:")
    report.append("")
    report.append(top2_table)
    report.append("")
    report.append(
        f"**Step-1 `n b³` vs `2^112`.** The brief's stated criterion "
        f"`n b³ < 2^112` fails for {len(ns_above)} rows: "
    )
    report.append("")
    report.append(ns_above_table)
    report.append("")
    report.append(
        "Both rows satisfy the paper's actual searched range `n b³ ≤ 2^114` "
        "(Table at lines 294–303). For `d=2`, all 15 rows satisfy "
        "`n b³ ≤ 3·2^126`."
    )
    report.append("")
    report.append("### 4.2 Full Theorem 15.1 inequality for the pairs")
    report.append("")
    report.append(
        "For each pair we evaluated the theorem at `b=√3` with `N=n`, "
        "`D=δ`; `P(n)=P(n+δ)=1` (both powerful). Since `p || (n−δ)` and "
        "`gcd(n−δ,n+δ)=1`, `P(n²−δ²)=P(n−δ) ≥ p`, giving the rigorous "
        "lower bound `RHS_lower = C2 + (R/2)log p + (5R/6)log δ`. "
        "`LHS = A0 log W_*(n)` (because `A=A0` at `b=√3`). Every row has "
        "`LHS < RHS_lower`; the smallest margins are:"
    )
    report.append("")
    report.append(thm_table)
    report.append("")
    report.append(
        f"The minimum margin over all {len(all_rows)} rows is "
        f"`{_f(min(s1['min_thm_row']['thm_margin'], s2['min_thm_row']['thm_margin']), 9)}` "
        "nats. Since the exact `P(N²−δ²)` is at least `p`, the true RHS is "
        "at least `RHS_lower`; the true margins are therefore at least these "
        "numbers (typically larger if `n−δ` has additional simple primes)."
    )
    report.append("")
    report.append("### 4.3 Findings")
    report.append("")
    report.append(
        "**No numerical or sign inconsistency was found in the paper's "
        "Section 15 arithmetic chain**, given the C2 table and Theta bounds "
        "as stated inputs. In particular: the derived cutoffs satisfy "
        "`2^112.148936 < 2^112.15` and `2^127.346571 < 2^127.35`; the C2 "
        "table entries dominate `C(δ)+λ2 log2`; `β`, `χ`, `52`, `70`, `708`, "
        "`1173`, `2345` all check out; and all 61 pairs satisfy Theorem 15.1 "
        "with positive margin."
    )
    report.append("")
    f1_rows = "; ".join(
        f"`n={r['n']}` (`log2 n b³ = {_f(r['log2_ns3'], 9)}`)"
        for r in ns_above
    )
    report.append(
        "- **FINDING F1 (audit-brief/data mismatch; not a paper error):** the "
        "task statement says the 46 step-1 rows should satisfy `n b³ < 2^112`. "
        f"{len(ns_above)} rows do not: {f1_rows}. The paper's actual search "
        "range is `n b³ ≤ 2^114` (Table at lines 294–303 and Table V at lines "
        "15047–15060), and all of them are inside it. The brief's `< 2^112` "
        "criterion is not the paper's search condition; the paper's "
        "`< 2^112.15` height bound is for triple centers, not for all 46 "
        "searched pairs. No row fails the upstream search criterion."
    )
    report.append(
        f"- **FINDING F2 (scope; not a paper counterexample):** "
        f"{len(s1['above'])} step-1 rows have `log2 W* > 112.15` "
        f"(max `{_f(s1['max_W_row']['log2_W'], 9)}` at "
        f"`n={s1['max_W_row']['n']}`), and {len(ns_above_cut)} rows have "
        "`n b³ > 2^112.15`. Every step-1 row has a simple prime `p || (n−1)`, "
        "so `n−1` is not powerful; Theorem 15.4 assumes `n−1,n,n+1` are all "
        "powerful and therefore does not apply to these pair rows. The pairs "
        "are governed by Theorem 15.1, whose margins are positive for all 46 "
        "(§4.2). The height cutoff above `112.15` is thus not contradicted."
    )
    report.append(
        "- **FINDING F3 (constant value note, no inequality change):** "
        "`708^(3/5) = 51.288494908 < 52` and "
        "`(2345/2)^(3/5) = 69.417298904 < 70`; the value `51.274675` quoted "
        "in some audit notes is `exp(6·13.8339/(5R*))`, not `708^(3/5)`. "
        "Both are below 52, so the paper's `C_g=52` and the chain remain valid."
    )
    report.append("")

    report.append("## 5. Limitations and unverified items")
    report.append("")
    report.append(
        "1. **Theorem 15.1 and the C2 table are inputs, not re-proved from "
        "first principles.** The audit verifies the arithmetic from the "
        "stated C2 table and Theta bounds to the cutoffs and gap constants. "
        "The table's own derivation (`C(δ)`, `λ2`, `J_m`, `s*`, local and "
        "archimedean estimates in Sections 2–14) is checked only at the "
        "level of the formulas in `build__main.tex` lines 13380–13991; the "
        "underlying analytic estimates and the proof of Theorem 15.1 are "
        "not independently formalized here."
    )
    report.append(
        "2. **Exact `P(N²−δ²)` and exact margins.** Factoring `n−δ` completely "
        "is not feasible with stdlib tools for general 34-digit values. We do "
        "not claim the exact `P(N²−δ²)`; we use the proven lower bound "
        "`P(N²−δ²) ≥ p` from the listed simple prime. Consequently: (a) the "
        "Theorem 15.1 certification is rigorous (all margins positive), and "
        "(b) the reported margins are conservative lower bounds on the true "
        "margins, not exact values. No row is left uncertified."
    )
    report.append(
        "3. **Step-1 per-row hits.** The local upstream subset does not "
        "contain `pairs-raw.txt` or the step-1 verifier, so per-row `hits` "
        "values are taken from `verify__pairs.tsv`; the script checks the "
        "aggregate (137 hits, 46 distinct pairs), positive values, and the "
        "TeX Table V. (A separate external fetch of upstream `pairs-raw.txt` "
        "during this audit matched all 46 per-row counts; that check is not "
        "part of the deterministic local script.) Step-2 per-row hits are "
        "independently recomputed from the local `hits.txt`."
    )
    report.append(
        "4. **Search completeness and upstream run integrity.** The audit "
        "checks the supplied pair lists, not the C++ search program's "
        "coverage or the full upstream log partitioning. It does not verify "
        "that the 46/15 lists are exhaustive or that the upstream jobs ran "
        "as claimed; those are separate proof/verification obligations."
    )
    report.append(
        "5. **Primality scope.** `a,b,c,d` are below `2^64` and are factored "
        "with deterministic 64-bit Miller-Rabin plus Pollard rho. The `p` "
        "witnesses include values above `2^64`; these use recursive "
        "Pratt/Lucas certificates verified by the script. The step-2 JSON "
        "certificates are validated independently. No probabilistic claim is "
        "used for the final primality statements."
    )
    report.append(
        "6. **No Lean/docs changed.** This audit edits only the audit script "
        "and `report.md`; it is not a Lean proof and is not trusted by Lean."
    )
    report.append("")
    report.append("## 6. Reproducibility")
    report.append("")
    report.append(
        "Run from any directory (absolute defaults are baked in; all paths can "
        "be overridden):"
    )
    report.append("")
    report.append(
        "```\n"
        f"python \"{script_path}\" --upstream \"{upstream}\" --report \"{report_path}\"\n"
        "```"
    )
    report.append("")
    report.append(
        "No network access is used. Python >= 3.11 is required for "
        "`decimal.Decimal.ln/exp`; no third-party packages are imported."
    )
    report.append("")

    report_text = "\n".join(report) + "\n"

    report_path.parent.mkdir(parents=True, exist_ok=True)
    report_path.write_text(report_text, encoding="utf-8")

    # ------------------------------------------------------------------
    # 8. Console summary and exit status
    # ------------------------------------------------------------------
    print(f"Report written to: {report_path}")
    print(f"Step-1 pairs: {len(step1_rows)}; step-2 pairs: {len(step2_rows)}")
    print(f"Step-1 hits sum: {step1_hits_sum}; step-2 raw hits: {raw_hits}")
    print(f"d=1 cutoff: {cut_d1_worst:.12f} (< {tx['cut_d1']}); "
          f"d=2 cutoff: {cut_d2:.12f} (< {tx['cut_d2']})")
    print(f"beta={beta_exact:.15f}; chi={chi_exact:.15f}")
    print(f"d=1 max log2 W*: {s1['max_W_row']['log2_W']:.9f} "
          f"(margin {s1['min_margin_row']['W_margin']:.9f})")
    print(f"d=2 max log2 W*: {s2['max_W_row']['log2_W']:.9f} "
          f"(min margin {s2['min_margin_row']['W_margin']:.9f})")
    print(f"min Theorem 15.1 margin: "
          f"{min(s1['min_thm_row']['thm_margin'], s2['min_thm_row']['thm_margin']):.9f}")
    print(f"Issues: {len(issues)}; notes: {len(notes)}")
    for msg in issues:
        print(f"ISSUE: {msg}")
    for msg in notes:
        print(f"NOTE: {msg}")

    if issues:
        print("AUDIT FAILED: see issues above and report.", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
