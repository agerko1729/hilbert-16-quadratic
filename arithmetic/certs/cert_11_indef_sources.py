"""Exact algebraic checks for sources with indefinite or negative-definite determinant.

Verifies:
  1. Logarithmic derivatives of J, |psi| and T_1 and the signs of six
     rational expressions in Lemma 11.3 (neg:highnonpositive, Step 4).
  2. Rational estimates and chart identities for Lemma 11.4 (neg:highpositive)
     and Lemma 11.5 (neg:highlarge).
  3. Six two-potential rational inequalities (A <= 1, q <= 1/3) and exact
     primitive identity for Lemma 11.6 (neg:lowsources, Steps 1-3).
  4. Six weighted-sum rational inequalities (1 <= A < (1+q)/k, 0 < q < 1/3)
     using FLINT integer polynomials with explicit denominator and closed-face
     checks for Lemma 11.6 (neg:lowsources, Steps 4-5).

Zero floating-point arithmetic; fails fast under `python -O`.
"""
from __future__ import annotations

import os
import sys

if not __debug__:
    raise RuntimeError("Certificates require Python assertions enabled (do not pass -O).")

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from _kernel import (
    Fraction,
    QQ,
    assert_eq_zero,
    assert_positive_flint,
    assert_same,
    emit_domain,
    fmpz_mpoly_ctx,
    require_assertions,
    sp,
    sympy_field,
)

require_assertions()


def _assert_sympy_field_positive(expr, faces: tuple[int, ...], label: str) -> int:
    """Assert BOTH numerator and denominator of a SymPy rational-field element
    have positive nonzero coefficients and retain a term when all specified
    axes are set to zero. Return the numerator term count.
    """
    for part_name, poly in (("numer", expr.numer), ("denom", expr.denom)):
        assert poly, f"{label}:{part_name} is zero"
        assert min(poly.values()) > 0, f"{label}:{part_name} has nonpositive coeff"
        if faces:
            assert any(all(exps[i] == 0 for i in faces) for exps in poly), (
                f"{label}:{part_name} vanishes on closed face {faces}"
            )
    return len(expr.numer)


def _assert_flint_positive_on_faces(poly, faces: tuple[int, ...], label: str) -> int:
    n_terms = assert_positive_flint(poly)
    if faces:
        terms = poly.to_dict()
        assert any(all(exp[i] == 0 for i in faces) for exp in terms), (
            f"{label}: vanishes on closed face {faces}"
        )
    return n_terms


def _assert_flint_common_sign(poly, faces: tuple[int, ...], label: str) -> tuple[int, int]:
    terms = poly.to_dict()
    assert terms, f"{label}: identically zero"
    if faces:
        assert any(all(exp[i] == 0 for i in faces) for exp in terms), (
            f"{label}: vanishes on closed face {faces}"
        )
    vals = terms.values()
    lo, hi = min(vals), max(vals)
    if lo > 0:
        return 1, len(terms)
    if hi < 0:
        return -1, len(terms)
    raise AssertionError(f"{label}: mixed coefficient signs (min={lo}, max={hi})")


def _eval_sympy_poly_in_flint(sym_poly, sym_vars, subs_nd, ring):
    f = sp.Poly(sym_poly, *sym_vars, domain=sp.ZZ)
    powers = [
        [n**i * d**(m - i) for i in range(m + 1)]
        for (n, d), m in zip(subs_nd, f.degree_list())
    ]
    total = ring.constant(0)
    for exps, coeff in f.terms():
        term = ring.constant(int(coeff))
        for row, idx in zip(powers, exps):
            term *= row[idx]
        total += term
    return total


def verify_shifted_curvature_signs() -> None:
    """Verify the symbolic table and 6 shifted-curvature rational inequalities
    of Lemma 11.3 (neg:highnonpositive, Step 4) for 1/3 <= q < 1/2, q < p < 1-q.
    """
    # Part 1. Check the L_f, M_f table and the rescaled primitive.
    qs, ps, zs = sp.symbols("q p z")
    ks = 1 - qs
    c0s = 1 + ks - ps
    P1s = ps * c0s / ks
    Rs = zs * (1 - zs)
    us = ps - zs
    vs = ks - zs
    Ds = ks * ps + (qs - ps) * zs
    # Height derivative: d(omega)/dz = (1+A)*(z-p)*z^(k-3)*(1-z)^(-1-k)
    # Logarithmic derivative of |omega_z|:
    log_omz_z = 1 / (zs - ps) + (ks - 3) / zs + (1 + ks) / (1 - zs)

    # Check L_f = R*(log f)_z and M_f = R*(log |f'|)_z = R*((log |f_z|)_z - log_omz_z)
    # For J = (z/(1-z))^k * (1-z) = z^k * (1-z)^(1-k):
    logJ_z = ks / zs - (1 - ks) / (1 - zs)
    assert_same(Rs * logJ_z, vs)
    assert_same(Rs * (sp.diff(logJ_z, zs) / logJ_z + logJ_z - log_omz_z), 2 - 3 * zs + Rs * (ks - ps) / (us * vs))

    # For |psi| = (1-p)*z^k * (1-z)^(1-k) / |z-p|:
    logpsi_z = ks / zs - (1 - ks) / (1 - zs) - 1 / (zs - ps)
    assert_same(Rs * logpsi_z, Ds / us)
    assert_same(
        Rs * (sp.diff(logpsi_z, zs) / logpsi_z + logpsi_z - log_omz_z),
        2 - 3 * zs + Rs * ((qs - ps) / Ds + 3 / us),
    )

    # For T_1 = (P_1 - z) * z^k * (1-z)^(-k):
    logT1_z = -1 / (P1s - zs) + ks / zs + ks / (1 - zs)
    assert_same(Rs * logT1_z, us * (c0s - zs) / (P1s - zs))
    assert_same(
        Rs * (sp.diff(logT1_z, zs) / logT1_z + logT1_z - log_omz_z),
        (1 - zs) * (2 * c0s - 3 * zs) / (c0s - zs),
    )

    # With Phi = -F, let G_v = y^(1+q) Phi(y). The identity
    # h = (1-p)(1-z)^2 G_v gives Phi / omega_z = -R*h/u.
    hs = (1 - ps) * zs**2 / ks + (2 * ps - 1) * Rs / qs + ps * (1 - zs) ** 2 / (1 + qs)
    y_v = zs / (1 - zs)
    A_v = ps / (1 - ps)
    G_v = y_v**2 / ks - (1 - A_v) * y_v / qs + A_v / (1 + qs)
    assert_same((1 - ps) * (1 - zs) ** 2 * G_v, hs)

    # Part 2: Exact rational-field positivity on x >= 0, y > 0, t > 0
    ring, x, y, t = sympy_field("x,y,t", QQ)
    q = (2 + 3 * x) / (6 + 6 * x)
    k = 1 - q
    p = (q + y * k) / (1 + y)
    c0 = 1 + k - p
    P1 = p * c0 / k
    b = ring(2) / 5
    chi = 1 / q + b / k

    for left in (True, False):
        z = p * t / (1 + t) if left else (2 + 3 * t) / (3 + 3 * t)
        u, v = p - z, k - z
        R = z * (1 - z)
        D = k * p + (q - p) * z
        h = (1 - p) * z**2 / k + (2 * p - 1) * R / q + p * (1 - z) ** 2 / (1 + q)

        N_J = ((2 - 3 * z) * u * v + R * (k - p)) * (u + b * h * v) - chi * u**2 * v**2
        N_psi = ((2 - 3 * z) * D * u + R * ((q - p) * u + 3 * D)) * (u**2 + b * h * D) - chi * D**2 * u**2
        if left:
            N_end = (1 - z) * (2 * c0 - 3 * z) * (P1 - z + b * h * (c0 - z)) - chi * (c0 - z) ** 2 * u
            checks = (("N_J", N_J), ("N_psi", N_psi), ("N_L", N_end))
            factors = (q, k, 1 + q, p, z, 1 - z, D, u, v, c0 - z, P1 - z)
        else:
            N_J = -N_J
            N_end = chi * (c0 - z) * u * v - (1 - z) * (2 * c0 - 3 * z) * (u + b * h * v)
            checks = (("minus_N_J", N_J), ("N_psi", N_psi), ("minus_N_R", N_end))
            factors = (q, k, 1 + q, p, z, 1 - z, D, -u, -v, c0 - z)

        for idx, fac in enumerate(factors):
            _assert_sympy_field_positive(fac, (0,), f"shifted_{'L' if left else 'R'}_fac_{idx}")

        counts = {}
        for name, expr in checks:
            counts[name] = _assert_sympy_field_positive(
                expr, (0,), f"shifted_{'L' if left else 'R'}_{name}"
            )

        emit_domain(
            f"neg:highnonpositive_{'left' if left else 'right'}",
            variables=["x", "y", "t"],
            zero_allowed=["x"],
            substitutions={"q": str(q), "p": str(p), "z": str(z)},
            positive_factors=["q", "k", "1+q", "p", "z", "1-z", "D", "|p-z|", "|k-z|", "c0-z"],
            numer_terms=counts,
        )


def verify_high_positive_and_large_bounds() -> None:
    """Verify the exact algebraic identities in Lemma 11.4 (neg:highpositive)
    and the rational estimates in Lemma 11.5 (neg:highlarge).
    """
    # --- Lemma 11.4 (neg:highpositive) identities ---
    q, A, u_s = sp.symbols("q A u_s")
    k = 1 - q
    t = 1 / (1 + 2 * q)
    p = A / (1 + A)
    gamma = q * (1 + q) * t**2
    nA = (1 - p) * (k - p)

    # Step 2: 1 - (k/(1+q)) * ((2+q)/(2-q) + q/(1+q)) > 0 on 1/3 <= q < 1
    q_sub = (1 + 3 * u_s) / (3 * (1 + u_s))
    gap_step2 = (1 - (k / (1 + q)) * ((2 + q) / (2 - q) + q / (1 + q))).subs(q, q_sub)
    num_g, den_g = sp.fraction(sp.factor(gap_step2))
    for poly_e in (num_g, den_g):
        coeffs = sp.Poly(poly_e, u_s, domain="QQ").coeffs()
        assert coeffs and all(c > 0 for c in coeffs)
        assert poly_e.subs(u_s, 0) > 0

    # Step 3: C_b, d_b, W_b'(0), W_b'(0) + k C_b identities
    Cb = k * (t / A) ** 2 - t / A
    db = t**2 * (k - (1 + q) * A) * (1 + A) ** 2 / A**2
    assert_same(k * Cb + gamma, db * nA)
    # At y = A (z = p): T_A'(0) = -Z_A(p) = -(1-p)*p^2*(c_A - p) = -(1-p)*p^2*(1 + k - 2p)
    # W_b = -gamma*F + d_b*T_A, so W_b'(0) = gamma - d_b*(1-p)*p^2*(1+k-2p).
    Wb_prime0 = gamma - db * (1 - p) * p**2 * (1 + k - 2 * p)
    assert_same(Wb_prime0, t**2 * (q * (1 + q) - (k - 2 * p) * (1 + k - 2 * p)))
    assert_same(Wb_prime0 + k * Cb, db * (1 - p) * (k - p - p**2 * (1 + k - 2 * p)))

    # Step 4: oblique chart corrected-coefficient positivity identity
    r = sp.Symbol("r")
    c = 1 + (2 * q - 1) * r
    Q = r / c
    B = 2 * q * Q - q - 1
    Chat = q * (q * Q - 1)
    assert_same(
        4 * (Q - 1) * (Q * (Q + 1) * B**2 / ((1 + 2 * Q) ** 2 * (Q - 1)) - Chat),
        k**2 - B**2 / (1 + 2 * Q) ** 2,
    )
    assert_same((1 + 2 * Q) * k - B, 2 / c)

    # Compute the restriction of -dot Y=dot x-r dot y to div=0
    # directly from (10.1), with C=k*r^2-r.
    y, e, j = sp.symbols("y e j")
    d = 1 - A
    R = lambda y: (k*r**2-r)*y**2 + e*y + j - A*t - d*A*t/y + q*(A*t/y)**2
    d1, e1 = R(-1)/(1+A), R(A)/(1+A)
    xdiv = -t*(d+y)
    y0 = ((d*r+e)/c - t*d)/(r+t)
    J1 = k*r - q*t
    D0 = (r+t)*(J1-t)*(y-A)*(1+y) - (d1-e1)*(y-A) + e1*(1+A)
    neg_dot_Y = q*xdiv**2 + (d+y)*xdiv + (k*r**2-r)*y**2 + e*y+j - r*(xdiv*y+A*t)
    assert_same(d1-e1, (r+t)*(d*J1-c*y0))
    assert_same(D0, neg_dot_Y)
    assert_same(sp.diff(D0,y).subs(y,A), (r+t)*(c*(y0-A)+A*r-t))

    emit_domain(
        "neg:highpositive_identities",
        domain="1/3 <= q < 1, 0 < A < k/(1+q). Step 4: r=r_+, c>0.",
        identities=[
            "step2_margin_positive",
            "k*Cb+gamma=db*nA",
            "Wb_prime_at_section",
            "step4_corrected_coeff_identity",
            "d1-e1, -dot Y on div=0, D0'(A)",
        ],
    )

    # Rational estimates in Lemma 11.5 (neg:highlarge).
    x = sp.Symbol("x")
    s = 1 - 2 * q
    F = Fraction

    assert_same(6 * k * q - sp.Rational(4, 3), 6 * (q - sp.Rational(1, 3)) * (sp.Rational(2, 3) - q))
    assert_same(sp.Rational(1, 5) - s / (1 + 2 * q), 12 * (q - sp.Rational(1, 3)) / (5 * (1 + 2 * q)))

    xmax, Amax = F(1, 3), F(1, 2)
    assert Amax * (1 + xmax) < 1 and Amax / (1 - Amax * (1 + xmax)) == F(3, 2)
    assert Amax * (1 + 2 * xmax) < 1
    assert_same((1 + x) ** (-2) - (1 - 2 * x / (1 + x)), x**2 / (1 + x) ** 2)

    K = F(1, 25)
    tiny = K**2 * xmax
    assert tiny == F(1, 1875) and K * xmax == F(1, 75)
    assert (1 + tiny) * (1 + 2 * tiny * xmax) / (1 - tiny * xmax) ** 3 < F(11, 10)
    assert_same(
        (1 - k * x / q) * (1 + sp.Rational(11, 10) * x / q),
        1 + (1 + sp.Rational(1, 10) / q) * x - sp.Rational(11, 10) * k * x**2 / q**2,
    )
    assert 1 + F(1, 10) / F(1, 3) == F(13, 10) < 2
    assert 2 - (1 + xmax) ** 3 / 625 > 0
    assert F(1, 2) - 2 * K**2 > F(9, 20)
    assert tiny + 2 * K**2 / F(9, 20) < 1

    eta = F(2, 125)
    assert 4 * K**3 == eta**2 and eta + (1 - eta) * F(9, 4) > 2
    assert (3 * F(1, 2) - 1) / 2 == F(1, 4) and F(1, 2) ** 2 == F(1, 4)
    ratio = (1 - eta) * (1 - F(1, 75) ** 2) * 2 / F(6, 5)
    assert ratio > 1

    emit_domain(
        "neg:highlarge_pole_bounds",
        domain="1/3 <= q < 1/2, 0 < x < q/(2-q) < 1/3, A < x/625",
        A_upper=str(tiny),
        eta_upper=str(eta),
        final_lower=str(ratio),
    )


def verify_low_source_small_A() -> None:
    """Verify the primitive identity (neg:primitive) and the 6 rational
    inequalities of Lemma 11.6 (neg:lowsources, Steps 1-3) for 0 < q <= 1/3, 0 < A <= 1.
    """
    # Part 1: Symbolic verification of d(Khat)/d(omega) == W in (neg:primitive)
    qs, As, d1s, e1s, ths = sp.symbols("q A d1 e1 theta")
    ys = sp.Symbol("y", positive=True)
    ks = 1 - qs
    ss = 1 - 2 * qs
    gams = qs * (1 + qs) / (1 + 2 * qs) ** 2
    # The primitive below differentiates correctly for any multiplier
    # of F. Fix that multiplier independently from the planar field.
    Cs, es, js = sp.symbols("C e j")
    ts = 1 / (1 + 2*qs)
    def R(y):
        x = -As*ts/y
        return qs*x*x + (1-As+y)*x + Cs*y*y + es*y + js
    scaled_F = -1/ks + (1-As)/(qs*ys) - As/((1+qs)*ys**2)
    scaled_W = (-gams*scaled_F - (Cs+gams/ks)
                + R(-1)/((1+As)*(1+ys)) - R(As)/((1+As)*(ys-As)))
    assert_same(scaled_W, -R(ys)/((ys-As)*(1+ys)))
    Fs = -ys**ks / ks + (1 - As) * ys ** (-qs) / qs - As * ys ** (-1 - qs) / (1 + qs)
    om_y = (ys - As) * (1 + ys) * ys ** (ks - 3)
    assert_eq_zero(sp.powsimp(-sp.diff(Fs, ys) - om_y, combine="exp"))
    Ws = -gams * Fs + ys**ks * (-ths + d1s / (1 + ys) - e1s / (ys - As))
    Khat = (
        gams * Fs**2 / 2
        + (As * (d1s - ths) + e1s) / (2 * qs) * ys ** (-2 * qs)
        + (d1s - e1s - ths * (1 - As)) / ss * ys**ss
        - ths / (2 * ks) * ys ** (2 * ks)
    )
    assert_eq_zero(sp.powsimp(sp.diff(Khat, ys) - om_y * Ws, combine="exp"))

    # Part 2: Exact rational-field positivity on j >= 0, chi >= 0, t > 0
    ring, j, chi, t = sympy_field("j,chi,t", QQ)
    q, A = 1 / (3 * (1 + j)), 1 / (1 + chi)
    k, s = 1 - q, 1 - 2 * q

    for name, val in (("q", q), ("A", A), ("k", k), ("s", s), ("1+q", 1 + q)):
        _assert_sympy_field_positive(val, (0, 1), f"smallA_param_{name}")

    # Left wing: u = t/(1+t), y = A*u
    u = t / (1 + t)
    y, delta = A * u, 1 - u
    ay = (k - q * y) / (1 + y) ** 2
    da = (q * y - 2 + q) / (1 + y) ** 3

    _assert_sympy_field_positive(1 + y, (0, 1), "smallA_L_1+y")
    _assert_sympy_field_positive(k + q * u, (0, 1), "smallA_L_k+qu")

    left_counts = {}
    for label, v in (("J", ring(0)), ("T_A", (k - q * A) / (1 + A) ** 2)):
        _assert_sympy_field_positive(ay - v, (0, 1), f"smallA_L_{label}_ay_minus_v")
        B_expr = 2 - u - y * delta * (1 / (1 + y) - da / (ay - v))
        test_expr = s * (1 - v / k) * B_expr**2 - 2 * (1 + y) * delta**3 * (ay - v)
        left_counts[label] = _assert_sympy_field_positive(test_expr, (0, 1), f"smallA_L_{label}")

    B_pole = 2 + u + u * delta * (q / (k + q * u) - A / (1 + y))
    left_counts["pole"] = _assert_sympy_field_positive(
        s * B_pole**2 - 2 * (1 + y) * delta * (k + q * u), (0, 1), "smallA_L_pole"
    )
    assert list(left_counts.values()) == [154, 271, 123]

    emit_domain(
        "neg:lowsources_smallA_left",
        variables=["j", "chi", "t"],
        zero_allowed=["j", "chi"],
        substitutions={"q": str(q), "A": str(A), "y": str(y)},
        positive_factors=["q", "A", "k", "s", "1+q", "1+y", "k+q*u", "a(y)-v"],
        numer_terms=left_counts,
    )

    # Right wing: x = 2q / ((3 - 2q)*(1 + t))
    x = 2 * q / ((3 - 2 * q) * (1 + t))
    for name, val in (("x", x), ("1+x", 1 + x), ("1-A*x", 1 - A * x)):
        _assert_sympy_field_positive(val, (0, 1), f"smallA_R_{name}")

    D = (1 + x) * (1 - A * x)
    Dx = 1 - A - 2 * A * x
    f = (q - k * x) / (1 + x) ** 2
    g = (q + k * A * x) / (1 - A * x) ** 2
    fx = -(1 + q - k * x) / (1 + x) ** 3
    gx = A * (1 + q + k * A * x) / (1 - A * x) ** 3
    m = (3 * q * (1 - A) + ring(1) / 2 + q) * x * (1 + 17 * x / 12) / q

    right_tests = [
        ("coeff_d1", (D + 2 * x * Dx) * f - 2 * x * D * fx - q - s * x * A / 2 - m * ((f + x * fx) * D - x * Dx * f)),
        ("coeff_n", 3 * D / x + (2 + m) * Dx),
        ("coeff_e1", -(D + 2 * x * Dx) * g + 2 * x * D * gx + q - s * x / 2 + m * ((g + x * gx) * D - x * Dx * g)),
    ]
    right_counts = {
        name: _assert_sympy_field_positive(expr, (0, 1), f"smallA_R_{name}")
        for name, expr in right_tests
    }
    assert list(right_counts.values()) == [89, 75, 115]

    emit_domain(
        "neg:lowsources_smallA_right",
        variables=["j", "chi", "t"],
        zero_allowed=["j", "chi"],
        substitutions={"q": str(q), "A": str(A), "x": str(x)},
        positive_factors=["q", "A", "k", "s", "x", "1+x", "1-A*x"],
        numer_terms=right_counts,
    )


def verify_low_source_intermediate_A() -> None:
    """Verify the 6 weighted-sum rational inequalities of Lemma 11.6
    (neg:lowsources, Steps 4-5) for 0 < q < 1/3, 1 <= A < (1+q)/k.
    """
    q, A, y = sp.symbols("q A y")
    k, s, d = 1 - q, 1 - 2 * q, 1 - A
    D = (1 + y) * (y - A)
    G = y**2 / k - d * y / q + A / (1 + q)
    v_star = (k - q * A) / (k * (1 + A) ** 2)

    # Check the algebraic cubic identity T^3 - (3*rho^2*T - 2*rho^3*X)*X^2 == (T - rho*X)^2*(T + 2*rho*X)
    Ts, Xs, rhos = sp.symbols("Ts Xs rhos")
    assert_same(Ts**3 - (3 * rhos**2 * Ts - 2 * rhos**3 * Xs) * Xs**2, (Ts - rhos * Xs) ** 2 * (Ts + 2 * rhos * Xs))

    def expressions(u_p, v_p, r_p, g_p):
        f_p = sp.factor(u_p / (1 + y) - v_p - r_p / (y - A))
        K_tilde = (A * (u_p - v_p) + r_p) / (2 * q) + (u_p - r_p - v_p * d) * y / s - v_p * y**2 / (2 * k)
        P_p = sp.factor(q * k / 2 * ((1 + q) * G * f_p + s * K_tilde + 3 * g_p * G**2 / (2 * y**2)))
        T_p = sp.factor(-y**2 * (k * f_p + y * sp.diff(f_p, y)) / D)
        X_p = sp.factor(-y**2 * sp.diff(T_p, y) / D)
        return P_p, T_p, X_p

    ring = fmpz_mpoly_ctx.get(["a", "b", "c"])
    a, b, c = ring.gens()
    one = ring.constant(1)
    qn, qd = a, 3 * (1 + a)
    an, ad = qd - qn + (qn + qd) * b, (qd - qn) * (1 + b)

    expected_counts = {
        (False, "J"): (2028, 6912),
        (False, "smooth_endpoint"): (2614, 6072),
        (False, "pole"): (2489, 5887),
        (True, "J"): (396, 242),
        (True, "smooth_endpoint"): (484, 251),
        (True, "pole"): (540, 451),
    }

    for right in (False, True):
        yn, yd = (2 + c, one) if right else (an * c, ad * (1 + c))
        subs_nd = [(qn, qd), (an, ad), (yn, yd)]
        faces = (1,)  # b >= 0 allows A = 1
        pos_factors = (q, k, s, 1 + q, A, 1 + A, y, 1 + y, y - A if right else A - y)

        for idx, (_, den_i) in enumerate(subs_nd):
            _assert_flint_positive_on_faces(den_i, faces, f"inter_{'R' if right else 'L'}_sub_den_{idx}")
        for fac in pos_factors:
            fac_flint = _eval_sympy_poly_in_flint(fac, (q, A, y), subs_nd, ring)
            _assert_flint_positive_on_faces(fac_flint, faces, f"inter_{'R' if right else 'L'}_fac_{fac}")

        rows = [
            ("J", (1, 0, 0, 0)),
            ("smooth_endpoint", (1, v_star, 0, k * v_star if right else 0)),
            ("pole", (0, 0, 1, 0)),
        ]
        for label, params in rows:
            P_p, T_p, X_p = expressions(*params)
            if not right:
                # Holder requires both signs separately, even if PX^2>T^3.
                for name, poly in [("T",T_p), ("X",X_p)]:
                    num,den = sp.factor(poly).as_numer_denom()
                    n,_ = _assert_flint_common_sign(
                        _eval_sympy_poly_in_flint(num,(q,A,y),subs_nd,ring),faces,label+name+"_num")
                    dsign,_ = _assert_flint_common_sign(
                        _eval_sympy_poly_in_flint(den,(q,A,y),subs_nd,ring),faces,label+name+"_den")
                    assert n == dsign, (label,name)
            rho = k * G / y
            test_expr = 3 * rho**2 * T_p - 2 * rho**3 * X_p - P_p if right else P_p * X_p**2 - T_p**3
            num_sym, den_sym = sp.factor(test_expr).as_numer_denom()
            num_flint = _eval_sympy_poly_in_flint(num_sym, (q, A, y), subs_nd, ring)
            den_flint = _eval_sympy_poly_in_flint(den_sym, (q, A, y), subs_nd, ring)
            n_sgn, n_terms = _assert_flint_common_sign(num_flint, faces, f"inter_{'R' if right else 'L'}_{label}_numer")
            d_sgn, d_terms = _assert_flint_common_sign(den_flint, faces, f"inter_{'R' if right else 'L'}_{label}_denom")
            assert n_sgn == d_sgn, f"inter_{'R' if right else 'L'}_{label}: negative sign"
            assert (n_terms, d_terms) == expected_counts[(right, label)], (
                f"Term count mismatch for {(right, label)}: got {(n_terms, d_terms)}"
            )

            emit_domain(
                f"neg:lowsources_inter_{'right' if right else 'left'}_{label}",
                variables=["a", "b", "c"],
                zero_allowed=["b"],
                tests=["3*rho^2*T-2*rho^3*X>P"] if right else ["T>0","X>0","P*X^2>T^3"],
                substitutions={
                    "q": f"({qn})/({qd})",
                    "A": f"({an})/({ad})",
                    "y": f"({yn})/({yd})",
                },
                positive_factors=[str(fac) for fac in pos_factors],
                numer_terms=n_terms,
                denom_terms=d_terms,
            )


def run_all() -> None:
    require_assertions()
    verify_shifted_curvature_signs()
    verify_high_positive_and_large_bounds()
    verify_low_source_small_A()
    verify_low_source_intermediate_A()
    print("cert_11_indef_sources: ALL CHECKS PASSED")


if __name__ == "__main__":
    run_all()
