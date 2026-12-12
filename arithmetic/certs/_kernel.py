"""Shared exact-arithmetic kernel for the H(2) = 4 certificate suite.

The certificates require assertions (no -O/-OO) and use integer, rational
or rigorous ball arithmetic. The --domains option logs selected calculations.
Rational identities apply where the original expressions are defined.
For inequalities, the modules check the indicated signs and closed faces.
The paper supplies the domain reductions and any remaining sign arguments.
"""
from __future__ import annotations

import json
import os
import sys
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Certificates require Python assertions enabled (do not pass -O).")

os.environ.setdefault("SYMPY_GROUND_TYPES", "python")

import sympy as sp
from sympy.polys.domains import QQ, ZZ
from sympy.polys.fields import field as sympy_field

try:
    from flint import arb, fmpz_mpoly_ctx
except ImportError as exc:  # pragma: no cover
    raise RuntimeError("python-flint is required for exact certificate verification.") from exc

assert ZZ.dtype is int


def require_assertions() -> None:
    """Fail fast if Python was started with -O or -OO."""
    if not __debug__:
        raise RuntimeError("Certificates require Python assertions enabled (do not pass -O).")


def emit_domain(label: str, **details: object) -> None:
    """Emit a deterministic JSON domain record when --domains is passed."""
    if "--domains" in sys.argv:
        payload = dict(test=label, **details)
        print("DOMAIN " + json.dumps(payload, sort_keys=True))


def assert_eq_zero(expr) -> None:
    """Assert that a SymPy rational/symbolic expression simplifies identically to zero."""
    residual = sp.cancel(expr)
    assert residual == 0, f"Expected 0, got {residual}"


def assert_same(lhs, rhs) -> None:
    """Assert exact algebraic equality of two SymPy expressions."""
    assert_eq_zero(lhs - rhs)


def assert_positive_orthant_sympy(expr, *variables) -> None:
    """Verify strict positivity on the open positive orthant by checking BOTH
    reduced numerator and denominator polynomials have strictly positive
    rational coefficients (never relying on reduced denominator sign conventions).
    """
    num, den = sp.fraction(sp.factor(expr))
    for poly_expr in (num, den):
        coeffs = sp.Poly(poly_expr, *variables, domain="QQ").coeffs()
        assert coeffs and all(c > 0 for c in coeffs), f"Non-positive coeff in {poly_expr}"


def assert_positive_flint(poly) -> int:
    """Assert a python-flint fmpz_mpoly is nonempty with all strictly positive integer coefficients."""
    terms = poly.to_dict()
    assert terms and min(terms.values()) > 0, "Polynomial is not strictly positive on orthant"
    return len(terms)


def divide_exact(a, b):
    """Exact polynomial division in python-flint fmpz_mpoly."""
    q, r = divmod(a, b)
    assert r == 0, "Nonzero remainder in exact division"
    return q


def substitute_flint(poly, numerators, denominators):
    """Substitute a_i / b_i and multiply by each b_i to its axis degree.

    The caller is responsible for the signs of the multipliers.
    """
    powers = [
        [a**j * b**(deg - j) for j in range(deg + 1)]
        for a, b, deg in zip(numerators, denominators, poly.degrees())
    ]
    total = 0
    for exponents, coeff in poly.to_dict().items():
        term = int(coeff)
        for row, j in zip(powers, exponents):
            term *= row[j]
        total += term
    return total


class IntPoly(dict):
    """Sparse integer polynomial on 4 variables with no zero entries."""

    def __init__(self, src):
        if type(src) is int:
            src = {(0, 0, 0, 0): src}
        super().__init__((k, c) for k, c in src.items() if c)

    def __add__(self, other):
        out = self.copy()
        for k, c in IntPoly(other).items():
            out[k] = out.get(k, 0) + c
        return IntPoly(out)

    def __mul__(self, other):
        out = {}
        other = IntPoly(other)
        for (a, b, c, d), m in self.items():
            for (i, j, k, l), n in other.items():
                key = (a + i, b + j, c + k, d + l)
                out[key] = out.get(key, 0) + m * n
        return IntPoly(out)

    __radd__ = __add__
    __rmul__ = __mul__

    def __neg__(self):
        return IntPoly({k: -c for k, c in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __pow__(self, n: int):
        assert type(n) is int and n >= 0
        acc = IntPoly(1)
        for _ in range(n):
            acc = acc * self
        return acc


AXES4 = tuple(IntPoly({tuple(int(i == j) for j in range(4)): 1}) for i in range(4))


def from_sympy_field_poly(expr) -> IntPoly:
    """Convert a rational-field element with reduced denominator 1 and integral coefficients."""
    assert expr.denom == 1, f"Denominator not cleared: {expr.denom}"
    out = {}
    for powers, c in expr.numer.items():
        assert len(powers) <= 4 and c.denominator == 1
        out[powers + (0,) * (4 - len(powers))] = int(c.numerator)
    return IntPoly(out)


def pull_axis(expr: IntPoly, axis: int, num: IntPoly, den: IntPoly) -> IntPoly:
    """Compute den^deg * expr(..., axis=num/den, ...)."""
    deg = max(k[axis] for k in expr)
    rows = [{} for _ in range(deg + 1)]
    for k, c in expr.items():
        rows[k[axis]][k[:axis] + (0,) + k[axis + 1 :]] = c
    accum = IntPoly(rows[-1])
    mult = IntPoly(1)
    for row in reversed(rows[:-1]):
        mult = mult * den
        accum = accum * num + IntPoly(row) * mult
    return accum


def assert_positive_intpoly(p: IntPoly, faces: tuple[int, ...] = ()) -> int:
    """Assert strictly positive integer coefficients and at least one term on the specified closed face."""
    assert p and all(type(c) is int and c > 0 for c in p.values())
    assert any(all(k[i] == 0 for i in faces) for k in p)
    return len(p)


__all__ = [
    "AXES4",
    "Fraction",
    "IntPoly",
    "QQ",
    "ZZ",
    "arb",
    "assert_eq_zero",
    "assert_positive_flint",
    "assert_positive_intpoly",
    "assert_positive_orthant_sympy",
    "assert_same",
    "divide_exact",
    "emit_domain",
    "fmpz_mpoly_ctx",
    "from_sympy_field_poly",
    "pull_axis",
    "require_assertions",
    "sp",
    "substitute_flint",
    "sympy_field",
]
