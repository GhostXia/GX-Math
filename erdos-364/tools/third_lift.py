"""Entry 080. Test index conditions without constructing giant centers."""
from math import gcd, isqrt

from pell_index_chain import center, trace_mod


def pullback(j, i):
    """Check the sufficient hypotheses for descending C_j to C_i."""
    if not (0 < i < j and i % 2 and j % 2):
        return False
    for a, b in ((i, j), (i+2, j+2)):
        ratio, rem = divmod(b, a)
        if rem or gcd(ratio, center(a, ratio, D=2, u=1, v=1)) != 1:
            return False
    return True


def lift(y, p, h, r=1):
    """Indices r+h*t with T_index(y) = 3 mod p², encoded by (residue, period)."""
    if p < 3 or any(p % d == 0 for d in range(2, isqrt(p)+1)) or h <= 0 or r < 0:
        raise ValueError("expected an odd prime, positive step and nonnegative index")
    a = trace_mod(y, r, p*p)
    b = (trace_mod(y, r+h, p*p) - a) % (p*p)
    if trace_mod(y, h, p*p) != 1 or (a-3) % p or b % p:
        raise ValueError("not a valid affine branch at this prime")
    if not b:
        return (r % h, h) if a == 3 else None
    t = ((3-a)//p * pow(b//p, -1, p)) % p
    return (r+h*t) % (h*p), h*p


if __name__ == "__main__":
    assert lift(17, 7, 3) == (10, 21)
    assert lift(17, 7, 3, 2) == (11, 21)
    assert trace_mod(17, 11, 47**2) == 3 + 2*611
    assert lift(26102926097, 7, 3) is None  # T_7(17)
    assert lift(577, 7, 6) == (37, 42)
    assert lift(577, 41, 10) == (51, 410)
    # Take both conjugate branches and solve by CRT.
    assert lift(577, 7, 6, 5) == (5, 42)
    assert lift(577, 41, 10, 9) == (359, 410)
    t = ((359-5)//2 * pow(21, -1, 205)) % 205
    j = 5 + 42*t
    assert j == 2819
    for p in (7, 41):
        assert trace_mod(577, j, p*p) == 3
    assert trace_mod(577, j, 23**2) == 233  # a new simple divisor
    assert pullback(33, 3)
    assert not pullback(19, 1)
    assert center(21, 49, D=2, u=1) == 0 and center(3, 49, D=2, u=1) == 7
    assert [r for r in range(287) if (1+10*r) % 7 == (1+6*r) % 41 == 0] == [198]
    assert center(7, 239**2, D=2, u=1) == 239
    assert (-849 * pow(1230, -1, 239)) % 239 == 85
    assert (trace_mod(17, 2972, 239**2)-3) % (239**2) == 2*20315
    print("Third-term checks passed.")
