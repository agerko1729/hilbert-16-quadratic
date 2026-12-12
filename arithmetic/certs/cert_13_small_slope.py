"""Exact symbolic, rational, integer-interval, and Arb ball-arithmetic certificates
for Section 13: Small interior turn slopes via quadratic and adjoint comparison.

Consolidates the exact verifications for:
- Lemma `quart:lower` and Theorem `quart:sign` (turn expansions, regularized
  matching Jacobian, leading inverse-derivative coefficients -90 and 64, and matched cubic
  shift coefficients -1/2688 and -1/2835);
- Lemma `quart:algebra` (algebraic inequalities for F+TN, F+T(A/z+N)+2A(N-J),
  the speed-ratio monotonicity function Y(r,E), threshold 81*23^3 < 64*25^3,
  and affine slope 2/9 equality);
- Lemma `quart:adjoint` and Lemma `quart:impulse` (elementary coth and duration
  identities, short-duration polynomial comparison on (0, 3/2], endpoint and
  long-duration rational/Taylor estimates on [9, 30] and [30, infinity), and
  dual verification of the two scalar inequalities (quart:test) on [3/2, 9] and
  [9, 30] by both 10^-45 pure-integer outward-rounded interval arithmetic and
  192-bit python-flint Arb ball arithmetic).

Arb uses rigorously rounded real balls. No machine-float estimates enter the tests.
"""
from __future__ import annotations

import os
import sys
from fractions import Fraction
from functools import lru_cache
from math import isqrt

if not __debug__:
    raise RuntimeError("Certificates require Python assertions enabled (do not pass -O).")

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from flint import arb, ctx as flint_ctx
from _kernel import (
    assert_eq_zero,
    assert_positive_orthant_sympy,
    assert_same,
    emit_domain,
    require_assertions,
    sp,
)

Q = sp.Rational
F = Fraction


# ============================================================================
# 1. Turn expansions, inverse Jacobian, and cubic turn matching
#    (Proposition quart:surface, Lemma quart:lower, Theorem quart:sign)
# ============================================================================

def verify_turn_expansions() -> None:
    """Verify the partial-duration turn expansions (quart:expansion), the
    regularized matching Jacobian, the leading coefficients for
    t^3 * Lambda_z and Gamma_z / t^2 (Lemma quart:lower), and
    the matched third-derivative coefficients -1/2688 and -1/2835
    (Theorem quart:sign, Step 1).
    """
    require_assertions()

    t, lam, eta = sp.symbols("t lam eta")

    def poly(expr, deg: int):
        return sp.series(expr, t, 0, deg + 1).removeO().expand()

    def coeff_t(expr, deg: int):
        return sp.factor(poly(expr, deg).coeff(t, deg))

    # Normalize W(x(0)) = 1 at the turn. Here h(t) = x(t) - x(0).
    V = t
    h = -t**2 / 8
    z = t / 6
    for j in (2, 4):
        w = 1 + lam * h + eta * h**2 / 2
        V += coeff_t(w, j) * t**(j + 1) / (j + 1)
        z += coeff_t((1 - z**2) / 2 - 2 * w * z / V, j) * t**(j + 1) / (j + 3)
        if j == 2:
            h += coeff_t(-V * (1 - z**2) / 4, 3) * t**4 / 4

    z_target = (
        t / 6
        + (2 * lam - 1) * t**3 / 360
        + (6 * lam**2 - 8 * lam + 2 - 9 * eta) * t**5 / 30240
    )
    assert_same(z, z_target)

    E_ser = poly(sp.exp(t / 2), 5)
    B_ser = 2 * z * (E_ser * (1 - z) / (1 + z)**2 + (1 + z) / (E_ser * (1 - z)**2))
    C_ser = 24 * z**2 * (
        E_ser**2 * (1 - z) / (1 + z)**4 + (1 + z) / (E_ser**2 * (1 - z)**4)
    )

    T = sp.Integer(0)
    for deg in (2, 4, 6):
        T += coeff_t(T / (2 * z) - B_ser, deg - 1) * t**deg / (deg - 3)
    G = sp.Integer(0)
    for deg in (3, 5):
        G += coeff_t(G / z + C_ser, deg - 1) * t**deg / (deg - 6)

    T_target = (
        2 * t**2 / 3
        + (19 - 48 * lam) * t**4 / 540
        + (1440 * lam**2 - 1248 * lam + 277 + 864 * eta) * t**6 / 544320
    )
    G_target = -4 * t**3 / 9 - 2 * (12 * lam - 1) * t**5 / 135
    assert_same(T, T_target)
    assert_same(G, G_target)

    # At t = 0 the Jacobian is triangular with diagonal entries 1/180 and -1/315.
    Qz = sp.cancel((z - t / 6) / t**3).subs(t, 0)
    Qt = sp.cancel((T + 16 * t * z - 10 * t**2 / 3 + t**4 / 108) / t**6).subs(t, 0)
    assert_same(Qz.diff(lam), Q(1, 180))
    assert_eq_zero(Qz.diff(eta))
    assert_same(Qt.diff(eta), -Q(1, 315))

    # Leading perturbation response to a z-difference c_j t^j (odd j >= 3).
    w6 = h.coeff(t, 2)**3 / 6
    wv5 = w6 - w6 / 7
    z1 = z.coeff(t, 1)
    d7 = -2 * z1 * wv5 / (7 + 2)
    assert_same(w6, -Q(1, 3072))
    assert_same(wv5, -Q(1, 3584))
    assert_same(d7, Q(1, 96768))

    Z = sp.Symbol("Z")
    b0 = 2 * Z * ((1 - Z) / (1 + Z)**2 + (1 + Z) / (1 - Z)**2)
    c0 = 24 * Z**2 * ((1 - Z) / (1 + Z)**4 + (1 + Z) / (1 - Z)**4)
    lt = -T.coeff(t, 2) / (2 * z1**2) - b0.diff(Z).subs(Z, 0)
    lg = -G.coeff(t, 3) / z1**2 + z1 * c0.diff(Z, 2).subs(Z, 0)
    assert_same(lt, -16)
    assert_same(lg, 32)

    def response(j: int):
        return lt / (j + 1 - 1 / (2 * z1)), lg / (j + 2 - 1 / z1)

    zl = z.coeff(t, 3).diff(lam)
    zb = z.coeff(t, 5).diff(eta)
    assert_same(T.coeff(t, 4).diff(lam), response(3)[0] * zl)
    assert_same(T.coeff(t, 6).diff(eta), response(5)[0] * zb)
    assert_same(G.coeff(t, 5).diff(lam), response(3)[1] * zl)

    mat = sp.Matrix([[zl, zb], [response(3)[0] * zl, response(5)[0] * zb]])
    dl, db = mat.inv() * sp.Matrix([d7, response(7)[0] * d7])
    dg = response(7)[1] * d7 - response(3)[1] * zl * dl - response(5)[1] * zb * db
    assert_same(dl, -Q(1, 2688))
    assert_same(dg, -Q(1, 2835))

    # Inverse derivatives in Lemma quart:lower at fixed T.
    lz, bz = mat.inv() * sp.Matrix([1, 0])
    assert_same(lz, -90)
    assert_same(response(3)[1] * zl * lz + response(5)[1] * zb * bz, 64)

    emit_domain(
        "quart:expansion_lower_sign",
        kind="symbolic_identities",
        domain="analytic ordinary turn with W(h)>0, lambda=W'(h), eta=W(h)W''(h), zeta=W(h)^2 W'''(h)",
        regularized_jacobian_diag=["1/180", "-1/315"],
        inverse_limits={"t^3*Lambda_z": "-90", "Gamma_z/t^2": "64"},
        cubic_match_shifts={"Lambda-lambda": str(dl), "G-Gamma": str(dg)},
    )


# ============================================================================
# 2. Algebraic bounds and speed-ratio monotonicity (Lemma quart:algebra)
# ============================================================================

def verify_algebraic_bounds() -> None:
    """Verify rational identities and strict orthant-positivity inequalities of
    Lemma quart:algebra, including (quart:alg), (quart:Y), the threshold
    81*23^3 < 64*25^3, and the affine slope 2/9 equality.
    """
    require_assertions()

    z, E, T, r, f, x = sp.symbols("z E T r f x")
    B = 2 * z * (E * (1 - z) / (1 + z)**2 + (1 + z) / (E * (1 - z)**2))
    C = 24 * z**2 * (E**2 * (1 - z) / (1 + z)**4 + (1 + z) / (E**2 * (1 - z)**4))
    J = B + 2 * (E - 1 / E)
    A = z**2 * sp.diff(B, z)
    F_expr = z**2 * sp.diff(C, z)
    N = (r**2 - 1) * (1 / E + E / r**2)

    def to_r(expr):
        return sp.factor(expr.subs(z, (r - 1) / (r + 1)))

    # Coefficient of T identity: A/z + N/2 = (f^2 + r^2)(r^2 - 1)/(f r^2).
    assert_same(to_r(A / z + N / 2).subs(E, f * r), (f**2 + r**2) * (r**2 - 1) / (f * r**2))

    # Both inequalities of (quart:alg) evaluated at T = 2(E-1)(1 - 1/r^2).
    T_base = 2 * (E - 1) * (1 - 1 / r**2)
    counts = {}
    for name, expr in (
        ("lower_F_plus_TN", F_expr + T * N),
        ("upper_F_plus_TAz_plus_TN_plus_2A_NminusJ", F_expr + T * (A / z + N) + 2 * A * (N - J)),
    ):
        shifted = sp.factor(to_r(expr).subs(T, T_base).subs(E, f * r).subs({r: 1 + r, f: 1 + f}))
        assert_positive_orthant_sympy(shifted, r, f)
        num, den = sp.fraction(shifted)
        num_poly = sp.Poly(num, r, f, domain="ZZ")
        den_poly = sp.Poly(den, r, f, domain="ZZ")
        assert min(num_poly.coeffs()) > 0 and min(den_poly.coeffs()) > 0
        counts[name] = (len(num_poly.coeffs()), len(den_poly.coeffs()))
        emit_domain(
            f"quart:algebra_{name}",
            domain="r>1, f>1, z=(r-1)/(r+1), E=f*r, T=2(E-1)(1-r^-2)",
            translation="r -> r+1, f -> f+1",
            denominator=str(sp.factor(den)),
            numerator_terms=len(num_poly.coeffs()),
            denominator_terms=len(den_poly.coeffs()),
        )
    assert counts["lower_F_plus_TN"][0] == 20
    assert counts["upper_F_plus_TAz_plus_TN_plus_2A_NminusJ"][0] == 25

    # Y(r, E) = 6A / (r - 1/r), erg(r, f), and dY/dr at fixed E.
    A_r = sp.cancel(to_r(A))
    Y_rE = 6 * A_r / (r - 1 / r)
    erg = f**2 * (5 * r**2 - 7 * r + 6) - 2 * f * (r + 1) - 6 * r**3 + 9 * r**2 - 3 * r
    Y_der_poly = f**2 * (r**3 - 6 * r**2 + 3 * r + 4) + 4 * r**4 + 3 * r**3 - 6 * r**2 + r

    assert_same(Y_rE.subs(E, f * r), 3 * (r - 1) * (f**2 * (2 - r) + r * (2 * r - 1)) / (f * r * (r + 1)))
    assert_same((T_base - 6 * A_r).subs(E, f * r), (r - 1) * erg / (f * r**2))
    assert_same(sp.diff(Y_rE, r).subs(E, f * r), 3 * Y_der_poly / (f * r**2 * (r + 1)**2))

    # Strict increase of erg in f >= 1 and positivity at f = 9*sqrt(r)/8.
    assert_positive_orthant_sympy(erg.diff(f, 2).subs(r, 1 + x), x)
    assert_positive_orthant_sympy(erg.diff(f).subs({f: 1, r: 1 + x}), x)
    assert_positive_orthant_sympy(erg.subs({f: Q(9, 8) * (1 + x), r: (1 + x)**2}), x)

    # Positivity of Y_der_poly at f^2 = 0 and f^2 = 81*r/64 (linear interpolation in f^2).
    assert_positive_orthant_sympy(Y_der_poly.subs(f, 0).subs(r, 1 + x), x)
    assert_positive_orthant_sympy(Y_der_poly.subs(f**2, Q(81, 64) * r).subs(r, 1 + x), x)

    # Integer threshold for R_0 = (23/25) exp(t/3): 81*23^3 < 64*25^3.
    assert 81 * 23**3 == 985527 < 1000000 == 64 * 25**3

    # Affine slope 2/9 equality: E = s^3, r = s^2 => 6A = 3(s - 1/s)(s^2 - 1/s^2).
    s = sp.Symbol("s", positive=True)
    ref_29 = 3 * (s - 1 / s) * (s**2 - 1 / s**2)
    assert_same(ref_29, 6 * A_r.subs({E: s**3, r: s**2}))

    emit_domain(
        "quart:algebra_Y_and_threshold",
        domain="r>1, f=E/r>1; Y_r positive for 0<=f^2<=81r/64; affine slope 2/9 at E=s^3, r=s^2",
        threshold_margin=1000000 - 985527,
    )


# ============================================================================
# 3. Elementary identities, short-duration polynomial bound, and endpoint
#    rational/Taylor constants (Lemma quart:adjoint, Lemma quart:impulse)
# ============================================================================

def endpoint_exp_bounds(x: Fraction) -> tuple[Fraction, Fraction]:
    """Enclose exp(x) for 0 < x <= 15 by the degree-40 Taylor sum.
    Bound the remaining tail by the last term times x/(41-x).
    """
    x = F(x)
    assert 0 < x <= 15
    term = lower = F(1)
    for j in range(1, 41):
        term *= x / j
        lower += term
    return lower, lower + term * x / (41 - x)


def verify_short_and_long_analytic_bounds() -> None:
    """Verify the short-duration polynomial bound (0 < t <= 3/2), elementary
    coth/duration identities, and all exact rational/Taylor endpoint margins
    used in Lemma quart:adjoint and Steps 1, 4, and 5 of Lemma quart:impulse.
    """
    require_assertions()

    # --- Elementary symbolic identities ---
    x_pos, E_pos, t_pos = sp.symbols("x_pos E_pos t_pos", positive=True)
    # 1 + x - x coth(x) = (E - 1 - 2x)/(E - 1) > 0 for E = exp(2x) > 1 + 2x.
    assert_same(1 + x_pos - x_pos * (E_pos + 1) / (E_pos - 1), (E_pos - 1 - 2 * x_pos) / (E_pos - 1))
    # E/r_* - (t/2 - 1) = t^2 / (4(E - 1 - t/2)) > 0.
    r_star = E_pos * (E_pos - 1 - t_pos / 2) / (1 + (t_pos / 2 - 1) * E_pos)
    assert_same(E_pos / r_star - (t_pos / 2 - 1), t_pos**2 / (4 * (E_pos - 1 - t_pos / 2)))
    # Strict decrease of U_0(t) = (25/23) exp(-t/3) + exp(-t/2)/t.
    U0 = Q(25, 23) * sp.exp(-t_pos / 3) + sp.exp(-t_pos / 2) / t_pos
    assert_same(-U0.diff(t_pos), Q(25, 69) * sp.exp(-t_pos / 3) + sp.exp(-t_pos / 2) * (1 / (2 * t_pos) + 1 / t_pos**2))
    # Long-duration ratio constants.
    assert F(13, 40) - F(1, 3) == -F(1, 120)
    assert F(14, 13) / F(23, 25) == F(350, 299)
    arg_long = F(7, 20) * 30
    exp_floor_21_2 = 1 + arg_long + arg_long**2 / 2
    assert exp_floor_21_2 > 3 and F(350, 299) / F(5, 4) / (1 - 3 / exp_floor_21_2) < 1

    # --- Short-duration bound: 0 < t <= 3/2, b = t^2, d = 6 + b/11 ---
    t, b, zz, ee, rr = sp.symbols("t b zz ee rr")
    d_t = 6 + t**2 / 11
    zb = t / d_t
    residual = sp.diff(zb, t) - (1 - zb**2) / 2 + 2 * zb / t
    assert_same(residual, t**2 * (11 - t**2) / (242 * d_t**2))
    # Compare cubic term of zbar against z_{lambda=0} = t/6 - t^3/360 + ...
    zb_t3 = sp.series(zb, t, 0, 4).removeO().expand().coeff(t, 3)
    assert zb_t3 > -Q(1, 360)

    rb = (1 + zb) / (1 - zb)
    b0 = 2 * zz * (ee * (1 - zz) / (1 + zz)**2 + (1 + zz) / (ee * (1 - zz)**2))
    a0 = sp.cancel((zz**2 * b0.diff(zz)).subs(zz, (rr - 1) / (rr + 1)))
    y0 = 6 * a0 / (rr - 1 / rr)
    ch, sh = (ee + 1 / ee) / 2, (ee - 1 / ee) / 2
    num_short = 6 * ((d_t**4 + 12 * t**2 * d_t**2 + 3 * t**4) * ch - (6 * t * d_t**3 + 10 * t**3 * d_t) * sh)
    den_short = d_t * (d_t**2 - t**2)**2
    assert_same(sp.cancel(y0).subs(rr, rb) / t, num_short / den_short)

    d_b = 6 + b / 11
    num_hi = 6 * (
        (d_b**4 + 12 * b * d_b**2 + 3 * b**2) * (1 + b / 8 + b**2 / 360)
        - (6 * d_b**3 + 10 * b * d_b) * (b / 2) * (1 + b / 24)
    )
    diff_poly = sp.Poly(d_b * (d_b**2 - b)**2 - num_hi, b, domain="QQ")
    lo_expr = 9 * b + 11 * b**2 - 3 * b**3 - b**4 / 5 - b**5 / 500 - b**6 / 500000
    lo_poly = sp.Poly(lo_expr, b, domain="QQ")
    assert all(c >= 0 for c in (diff_poly - lo_poly).all_coeffs())
    tail_poly = sp.Poly(sp.cancel((lo_expr - 9 * b) / b**2), b, domain="QQ")
    assert all(c < 0 for c in tail_poly.diff().all_coeffs())
    assert tail_poly.eval(Q(9, 4)) > 0

    # --- Rational & Taylor endpoint constants ---
    half = F(1, 2)
    q0_mid1 = lambda tau: (tau + 2) * (tau + 5) / (15 * tau**2)
    q0_mid2 = lambda tau: F(1, 20) + F(3, 10) / tau + 3 / (tau**2)
    assert F(1, 36) < q0_mid1(F(9)) < q0_mid1(F(3, 2)) < F(3, 4)
    assert F(1, 36) < F(1, 16) < q0_mid2(F(30)) < q0_mid2(F(9)) < F(1, 8)
    assert F(1, 8) * half == F(1, 4)**2 and F(7, 40) < F(1, 4)

    # Step 4: d_0 < sqrt(1/8) + 1/9 < 1/2.
    assert half - F(1, 9) > 0 and F(1, 8) < (half - F(1, 9))**2
    e_lo, e_hi = endpoint_exp_bounds(F(1))
    assert F(2718, 1000) < e_lo < e_hi < F(2719, 1000)

    for tau, minimum in ((9, F(2, 3)), (30, F(5, 7))):
        R_lo = F(23, 25) * endpoint_exp_bounds(F(tau, 3))[0]
        assert R_lo > (6 if tau == 9 else 300)
        U_hi = 1 / R_lo + 1 / (tau * endpoint_exp_bounds(F(tau, 2))[0])
        two_over_e_lo = F(2000, 2719)
        assert two_over_e_lo - 4 * U_hi * (1 - two_over_e_lo) > minimum

    # Return-leg length constants at k = 1/4: artanh(2k)/k <= 2 log 3.
    k_cap = F(1, 4)
    assert (1 + 2 * k_cap) / (1 - 2 * k_cap) == 3 and 1 / (2 * k_cap) == 2
    assert 2 * (3 - 1) == 4 and 4 * F(3, 2) == 6

    # Long range t >= 30: k = 7/40.
    k_long = F(7, 40)
    assert F(1, 16) * (half - F(3, 300)) == k_long**2
    alpha, beta = half - k_long, half + k_long
    assert alpha == F(13, 40) and 2 * k_long == F(7, 20)
    assert 2 * k_long / alpha == F(14, 13) and beta / alpha < 3
    assert 30 * (F(1, 3) - alpha) == F(1, 4)
    assert endpoint_exp_bounds(F(1, 4))[0] > F(5, 4)
    den_long = 1 - 3 / endpoint_exp_bounds(60 * k_long)[0]
    assert den_long > 0 and (2 * k_long / alpha) * F(4, 5) / den_long < F(23, 25)

    # Short range (0 < t <= 3/2) Steps 4 and 5.
    b_max = F(9, 4)
    assert b_max < 11 and F(1, 384) / (1 - b_max / (4 * 5 * 6)) < F(1, 360)
    assert endpoint_exp_bounds(F(3, 8))[1] < 2
    assert F(1, 3) * F(2, 3) / (2 * F(1, 4)) == F(4, 9)
    assert F(1, 4) / F(4, 9) == F(9, 16)
    assert F(9, 16) * F(3, 4) == F(27, 64) and b_max * F(27, 64) < 1

    # Long range (t >= 30) Step 5, splitting at q_0 = 1/25.
    assert 30 * half - 1 == 14
    margin = (1 - F(1, 14**2)) / 4
    assert F(7, 5) * F(1, 25) / half**2 == F(28, 125) < margin
    assert F(1, 4) - F(1, 16) == F(3, 16) == F(1, 4) * F(3, 4)
    assert 1 / (F(3, 4) - F(1, 4)) == 2
    assert F(1, 25) * (1 - F(14, 5) / e_lo**2) > F(9, 400) == F(3, 20)**2
    assert 1 / (8 + F(20, 3)) > F(1, 15)
    rate = half + F(1, 15)
    assert rate == F(17, 30) and rate**-2 == F(900, 289)
    assert F(7, 5) * F(1, 16) == F(7, 80)
    assert F(7, 80) / rate**2 < F(1, 30) + margin

    emit_domain(
        "quart:impulse_short_long_endpoints",
        kind="symbolic_and_rational_bounds",
        t_ranges=["(0,3/2]", "[9,30]", "[30,infinity)"],
        short_lower_bound=str(lo_expr),
        short_tail_at_right=str(tail_poly.eval(Q(9, 4))),
        exponential_floor_at_21_2=str(exp_floor_21_2),
    )


# ============================================================================
# 4. Pure-integer 10^-45 outward-rounded interval verification of (quart:test)
#    on [3/2, 9] and [9, 30] (Lemma quart:impulse, Step 6 — Implementation 1)
# ============================================================================

_SCALE = 10**45


class _IntBox:
    """Outward-rounded closed interval [a/10^45, b/10^45] using pure Python ints."""

    __slots__ = ("a", "b")

    def __init__(self, a: int, b: int | None = None) -> None:
        self.a = a
        self.b = a if b is None else b

    def __add__(self, y):
        if isinstance(y, int):
            return _IntBox(self.a + y * _SCALE, self.b + y * _SCALE)
        return _IntBox(self.a + y.a, self.b + y.b)

    __radd__ = __add__

    def __neg__(self):
        return _IntBox(-self.b, -self.a)

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        if isinstance(y, int):
            if y >= 0:
                return _IntBox(y * self.a, y * self.b)
            return _IntBox(y * self.b, y * self.a)
        a, b, c, d = self.a, self.b, y.a, y.b
        if a >= 0 and c >= 0:
            return _IntBox((a * c) // _SCALE, -((-b * d) // _SCALE))
        vals = (a * c, a * d, b * c, b * d)
        return _IntBox(min(vals) // _SCALE, -((-max(vals)) // _SCALE))

    __rmul__ = __mul__

    def rec(self):
        if self.a <= 0 <= self.b:
            raise ZeroDivisionError("Interval contains zero")
        return _IntBox((_SCALE * _SCALE) // self.b, -((-_SCALE * _SCALE) // self.a))

    def __truediv__(self, y):
        if isinstance(y, int):
            if y < 0:
                return -(self / (-y))
            return _IntBox(self.a // y, -((-self.b) // y))
        return self * y.rec()

    def __rtruediv__(self, x):
        return x * self.rec()

    def sqrt(self):
        assert self.a >= 0
        lo = isqrt(self.a * _SCALE)
        hi = isqrt(self.b * _SCALE)
        return _IntBox(lo, hi + (hi * hi != self.b * _SCALE))


_ONE_BOX = _IntBox(_SCALE)


def _rat_box(num: int, den: int = 1) -> _IntBox:
    return num * _ONE_BOX / den


@lru_cache(65536)
def _pos_exp_box(x: int) -> _IntBox:
    assert x >= 0
    if x == 0:
        return _ONE_BOX
    e = 0
    while (_SCALE << e) < 4 * x:
        e += 1
    lo = hi = l_term = u_term = _SCALE
    for j in range(1, 80):
        den = (j * _SCALE) << e
        l_term = (l_term * x) // den
        u_term = -((-u_term * x) // den)
        lo += l_term
        hi += u_term
        if u_term <= 1:
            break
    else:
        raise ArithmeticError("exp series did not converge")
    # Next and all subsequent term ratios are at most 1/4, so tail <= 2/_SCALE.
    hi += 2
    for _ in range(e):
        lo = (lo * lo) // _SCALE
        hi = -((-hi * hi) // _SCALE)
    return _IntBox(lo, hi)


def _point_exp_box(x: int) -> _IntBox:
    return _pos_exp_box(x) if x >= 0 else _pos_exp_box(-x).rec()


def _exp_box(x: _IntBox) -> _IntBox:
    if x.a == x.b:
        return _point_exp_box(x.a)
    return _IntBox(_point_exp_box(x.a).a, _point_exp_box(x.b).b)


def _coth_box(x: _IntBox) -> _IntBox:
    return 1 + 2 / (_exp_box(2 * x) - 1)


def _rmax_box(t: _IntBox) -> _IntBox:
    h = t / 2
    v = _exp_box(h)
    return (v - 1 - h) / (1 / v + h - 1)


def _Y_box(r: _IntBox, E: _IntBox) -> _IntBox:
    return 3 * (r - 1) / (r + 1) * (E * (2 - r) / (r * r) + r * (2 * r - 1) / E)


def _bands_box(a: _IntBox, b: _IntBox, early: bool) -> tuple[_IntBox, _IntBox]:
    def pot(x: _IntBox) -> _IntBox:
        if early:
            return (x + 2) * (x + 5) / (15 * x * x)
        return _rat_box(1, 20) + _rat_box(3, 10) / x + 3 / (x * x)

    q = _IntBox(pot(b).a, pot(a).b)
    if early:
        m = q / 3
    else:
        m = q * (_rat_box(1, 2) - _rat_box(75, 23) * _exp_box(-_IntBox(a.a, b.b) / 3))
    assert _rat_box(1, 36).b < q.a <= q.b < _SCALE
    assert 0 < m.a <= m.b < _rat_box(1, 4).a
    return q, m.sqrt()


def _affine_r_box(t: _IntBox, k: _IntBox) -> _IntBox:
    a, b = _rat_box(1, 2) + k, _rat_box(1, 2) - k
    z = (a * _coth_box(a * t / 2) - b * _coth_box(b * t / 2)) / (a - b)
    assert 0 < z.a <= z.b < _SCALE
    return (1 + z) / (1 - z)


def _phi_moment_box(t: _IntBox) -> _IntBox:
    return 4 - 32 / t + 96 / (t * t) + _exp_box(-t / 2) + (8 / t - 96 / (t * t)) * _exp_box(-t / 4)


def _dual_box(t: _IntBox, early: bool) -> bool:
    a, b = _IntBox(t.a), _IntBox(t.b)
    q, k = _bands_box(a, b, early)
    w = 2 - a / (_exp_box(a / 2) - 1)
    J = 2 - 4 * (1 - _exp_box(-w / 2)) / w
    L = _phi_moment_box(b)
    R = _rmax_box(b)
    gap = 1 - (R * R) * _exp_box(-a)
    add = 1 + 1 / R - 2 / a
    B = 1 / b + _IntBox(max(0, gap.a)) * _IntBox(max(0, add.a)) / 4
    if (q * L).b >= (J * B * _rat_box(99, 100)).a:
        return False
    r = _IntBox(_affine_r_box(a, _IntBox(k.b)).a, _affine_r_box(b, _IntBox(k.a)).b)
    return _Y_box(r, _exp_box(t / 2)).b < (a * _rat_box(99, 100)).a


def verify_middle_bands_integer() -> dict[str, int]:
    """Verify both scalar inequalities of (quart:test) on [3/2, 9] and [9, 30]
    via pure-integer outward-rounded interval arithmetic in units of 10^-45.
    """
    require_assertions()
    leaf_counts: dict[str, int] = {}
    for lo_half, hi_half, early in ((3, 18, True), (18, 60, False)):
        tasks = [(_SCALE * lo_half // 2, _SCALE * hi_half // 2)]
        count = 0
        while tasks:
            L, U = tasks.pop()
            try:
                if _dual_box(_IntBox(L, U), early):
                    count += 1
                    continue
            except ZeroDivisionError:
                pass
            mid = (L + U) // 2
            if U - L < _SCALE // 10**10:
                raise ArithmeticError(f"Bisection failed near ({L}, {U})")
            tasks.extend([(L, mid), (mid, U)])
        lo_str = str(F(lo_half, 2))
        hi_str = str(F(hi_half, 2))
        key = f"[{lo_str},{hi_str}]"
        leaf_counts[key] = count
        emit_domain(
            "quart:test_integer_intervals",
            t=[lo_str, hi_str],
            leaves=count,
            precision="10^-45 pure integer outward rounding",
            bound="Q0*L0 < 99*B0*J0/100 and Y(r_(1/4-k^2), E) < 99*t/100",
        )
    return leaf_counts


# ============================================================================
# 5. Independent 192-bit Arb ball-arithmetic verification of (quart:test)
#    on [3/2, 9] and [9, 30] (Lemma quart:impulse, Step 6 — Implementation 2)
# ============================================================================

def _arb_pt(val: Fraction) -> arb:
    return arb(val.numerator) / val.denominator


def _arb_ratio(t: arb) -> arb | None:
    """Enclose (r_*(t) - 1) / t at slope 1/4, or request subdivision."""
    x = t / 2
    den = x * ((-x).exp() + x - 1)
    if not (den > 0):
        return None
    return (x.sinh() - x) / den


def _arb_Y_over_rm1(r: arb, E: arb) -> arb:
    return 3 * ((2 - r) * (E / r)**2 + r * (2 * r - 1)) / (E * (r + 1))


def _arb_moments(w: arb) -> list[arb]:
    # M_j(w) = integral_0^w s^j exp(-s/2) ds for j = 0, 1, 2, 3.
    d = 2 * (-w / 2).exp()
    m = [2 - d]
    for j in range(1, 4):
        m.append(2 * j * m[-1] - w**j * d)
    return m


def _dual_arb(t: arb, early: bool) -> bool:
    if not (t > 0):
        return False
    half = arb(1) / 2
    E = (t / 2).exp()
    R0 = (t / 3).exp() * 23 / 25
    if early:
        Q0 = (1 + 7 / t + 10 / t**2) / 15
        k2 = Q0 / 3
    else:
        Q0 = arb(1) / 20 + 3 / (10 * t) + 3 / t**2
        k2 = Q0 * (half - 3 / R0)
    if not (Q0 > arb(1) / 36 and Q0 < 1 and k2 > 0 and k2 < half**2):
        return False
    k = k2.sqrt()
    C = (t * k).cosh()
    S = (t * k).sinh() / (2 * k)
    den = 1 / E - C + S
    if not (den > 0):
        return False
    r = (E - C - S) / den
    if not (r > 1 and (r - 1) * _arb_Y_over_rm1(r, E) < 99 * t / 100):
        return False
    ratio = _arb_ratio(t)
    if ratio is None:
        return False
    Rstar = 1 + t * ratio
    if not (Rstar > 1 and Rstar < E):
        return False
    s_star = t / (1 + E / Rstar)
    if not (s_star > 0):
        return False
    m_star = _arb_moments(s_star)
    J0 = m_star[0] - m_star[1] / s_star
    if not (J0 > 0):
        return False
    m_half, m_full = _arb_moments(t / 2), _arb_moments(t)
    L0 = (
        m_half[1] - 2 * m_half[2] / t + m_half[3] / t**2
        + (t * (m_full[0] - m_half[0]) - m_full[1] + m_half[1]) / 4
    )
    B0 = 1 / t
    extra = 1 + 1 / Rstar - 2 / t
    if extra > 0:
        B0 += (1 - (Rstar / E)**2) * extra / 4
    return bool(Q0 * L0 < 99 * B0 * J0 / 100)


def verify_middle_bands_arb() -> dict[str, int]:
    """Independently verify both scalar inequalities of (quart:test) on [3/2, 9]
    and [9, 30] using 192-bit python-flint Arb ball arithmetic directly.
    """
    require_assertions()
    flint_ctx.prec = 192
    leaf_counts: dict[str, int] = {}
    for lo, hi, early in ((F(3, 2), F(9), True), (F(9), F(30), False)):
        cells = 0
        stack = [(lo, hi, 0)]
        while stack:
            l, r, depth = stack.pop()
            if _dual_arb(_arb_pt(l).union(_arb_pt(r)), early):
                cells += 1
            else:
                assert depth < 40, f"Arb bisection exceeded depth 40 on [{l}, {r}]"
                mid = (l + r) / 2
                stack.extend(((l, mid, depth + 1), (mid, r, depth + 1)))
        key = f"[{lo},{hi}]"
        leaf_counts[key] = cells
        emit_domain(
            "quart:test_arb_balls",
            t=[str(lo), str(hi)],
            leaves=cells,
            precision="192-bit python-flint Arb balls",
            bound="Q0*L0 < 99*B0*J0/100 and Y(r_(1/4-k^2), E) < 99*t/100",
        )
    return leaf_counts


def run_all() -> None:
    verify_turn_expansions()
    verify_algebraic_bounds()
    verify_short_and_long_analytic_bounds()
    int_leaves = verify_middle_bands_integer()
    arb_leaves = verify_middle_bands_arb()
    print(
        f"cert_13_small_slope.py PASSED "
        f"(integer leaves={int_leaves}, arb leaves={arb_leaves})"
    )


if __name__ == "__main__":
    run_all()
