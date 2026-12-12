"""Exact algebraic certificate for Section 10: Indefinite and negative-definite sinks.

Verifies:
  1. Oblique chart transformations and identities for Lemma 10.4 (neg:sink) and
     Lemma 10.9 (neg:sinkind).
  2. Shell-mean and slope-decomposition identities for Lemma 10.3 (neg:unit) and
     Lemma 10.4 (neg:sink).
  3. Nine multivariate polynomial positivity tests (numerator, denominator, and
     closed boundary faces) for the exterior power-concavity and interior
     curvature bounds in Lemma 10.4 (neg:sink), plus direct rederivation from
     the profile J of Lemma 10.3 (neg:unit).

Zero floating-point arithmetic; fails fast under `python -O`.
"""
from __future__ import annotations

import os
import sys

if not __debug__:
    raise RuntimeError("Certificates require Python assertions enabled (do not pass -O).")

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from _kernel import (
    assert_eq_zero,
    assert_positive_flint,
    assert_same,
    emit_domain,
    fmpz_mpoly_ctx,
    require_assertions,
    sp,
)

require_assertions()


def _assert_flint_positive_on_faces(poly, faces: tuple[int, ...], label: str) -> int:
    """Assert a flint fmpz_mpoly is nonempty, has strictly positive coefficients,
    and retains at least one term that survives setting all closed-face variables to zero.
    """
    n_terms = assert_positive_flint(poly)
    if faces:
        terms = poly.to_dict()
        assert any(all(exp[i] == 0 for i in faces) for exp in terms), (
            f"{label}: vanishes on closed face {faces}"
        )
    return n_terms


def _assert_flint_common_sign(poly, faces: tuple[int, ...], label: str) -> tuple[int, int]:
    """Assert a flint fmpz_mpoly has all strictly positive or all strictly negative
    integer coefficients and does not vanish on the specified closed faces.
    Returns (sign, num_terms).
    """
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
    """Evaluate a SymPy ZZ-polynomial at rational substitutions (num_i / den_i)
    in a flint ring, clearing each den_i to the variable's degree.
    """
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


def verify_oblique_chart_identities() -> None:
    """Verify the oblique chart transformations and algebraic identities used in
    Lemma 10.4 (neg:sink, Step 2) and Lemma 10.9 (neg:sinkind, Steps 3a and 4).
    """
    # --- Part A: Negative-definite sink oblique chart (neg:sink, Step 2) ---
    h, A, r, x, y, f, g, j, X, Y = sp.symbols("h A r x y f g j X Y")
    k, d = 1 + h, 1 - A
    c = (1 + 2 * h) * r - 1
    C = k * r**2 - r
    a = r / c
    t = 1 / (1 - 2 * h)
    theta = C - h * (1 - h) * t**2 / k
    B = 1 - h - 2 * a * h
    P = 2 * a - 1
    gamma1 = a * (a - 1) / P**2
    C1 = h * (1 - a * h)

    dx = -h * x**2 + (d + y) * x + C * y**2 + (f * c - r * d) * y + j
    dy = x * y + g
    x1 = -h * x - (k * r - 1) * y + d - h * f
    y1 = x - r * y - f
    G = f * (d - h * f) + j - r * g

    assert_eq_zero(sp.diff(x1, x) * sp.diff(y1, y) - sp.diff(x1, y) * sp.diff(y1, x) - c)
    assert_eq_zero(dx - r * dy - (x1 * y1 + G))

    coords = sp.solve([x1 - X, y1 - Y], [x, y])
    pol = sp.Poly(sp.factor((-h * dx - (k * r - 1) * dy).subs(coords)), X, Y)
    d1 = 2 * a * d + (1 - 4 * a * h) * f
    for mon, coeff in [((2, 0), -a), ((1, 1), B), ((0, 2), C1), ((1, 0), d1)]:
        assert_same(pol.coeff_monomial(mon), coeff)

    # Divergence line identity (neg:line) for q = -h
    div_line = {x: -t * (d + y)}
    assert_same(y1.subs(div_line), -t * d - f - (r + t) * y)
    assert_eq_zero((P * (dx - r * dy) - (B * y1**2 + d1 * y1 + P * G)).subs(div_line))
    assert_same(dy.subs({x: -t * (d + y), g: A * t}), -t * (y - A) * (1 + y))

    # Coefficient and d1 upper bound identities
    assert_same(4 * ((1 + a) * C1 + gamma1 * B**2), k**2 - B**2 / P**2)
    assert_same(k * P - B, 2 / c)

    M = k * theta * (1 + A) ** 2 / (k + h * A)
    fmin = ((r + C + (1 - h) * t**2) * d - M) / c
    expected_d1 = (
        (A * (1 - 2 * h) * r - 1)
        * B
        * t**2
        / ((k + h * A) * c)
        * (-A * (1 - 2 * h) * c + (4 * h**2 + 4 * h - 3) * r - 2 * h - 1)
    )
    assert_same(d1.subs(f, fmin), expected_d1)

    emit_domain(
        "neg:sink_oblique_chart",
        chart="q=-h, C=k*r^2-r, c=(1+2h)*r-1",
        identities=[
            "dot_Y=X*Y+G",
            "dot_X_coeffs=(-a,B,C1,d1)",
            "divergence_line_identity",
            "4*(p1*C1+gamma1*B^2)=k^2-B^2/P^2",
            "k*P-B=2/c",
            "d1_at_M",
        ],
    )

    # --- Part B: Indefinite sink oblique chart identities (neg:sinkind, Steps 3a & 4) ---
    q, u_x, u_y = sp.symbols("q u_x u_y")
    kq = 1 - q
    tq = 1 / (1 + 2 * q)
    Cq = kq * r**2 - r
    cq = (1 - 2 * q) * r - 1
    aq = r / cq
    wq = 1 / cq
    Pq = 2 * aq - 1
    Bq = 1 + q + 2 * aq * q
    C1q = -q * (1 + aq * q)
    p1q = 1 + aq
    gamma1q = aq * (aq - 1) / Pq**2
    Lq = C1q / Bq**2 + gamma1q / p1q

    assert_same(wq, (1 - 2 * q) * aq - 1)
    assert_same(p1q * Lq, (aq + q) * wq / (Bq**2 * Pq**2))
    assert_same(r + tq, tq * Pq / wq)
    assert_same(kq * (Cq + q * (1 + q) * tq**2 / kq), (aq + q) * tq**2 * Bq / wq**2)

    Hq = tq * (aq + q)
    b0q = tq * q * Pq
    Sq = Pq * tq / (1 + A)
    assert_same(Hq + b0q, aq)
    assert_same(aq + tq * wq, Pq * tq)
    assert_same(2 * Hq, 1 + Pq * tq)
    assert_same(tq + wq * (r + Cq + (1 + q) * tq**2), (r + tq) * Hq)
    assert_same(cq * tq / (Bq**2 * (r + tq) ** 2), p1q * Lq / Hq)

    # Algebraic verification of the b-identity (neg:residues)
    Dq = (1 + A) / (u_x + u_y)
    b_expr = tq * Bq * (1 + u_x - u_y) - (1 + u_x) + (1 - (1 - A) * Hq) / Dq
    b_target = b0q + (aq - Sq) * u_x + (tq * wq - Sq) * u_y
    assert_same(b_expr, b_target)

    # Step 4 positive oblique chart (neg:plus) and quadratic factorization
    cp = 1 + (2 * q - 1) * r
    bp = ((1 - A) * r + sp.Symbol("e")) / cp
    e_sym = sp.Symbol("e")
    dx_q = q * x**2 + (1 - A + y) * x + Cq * y**2 + e_sym * y + j
    dy_q = x * y + A * tq
    Yp = -x + r * y - bp
    Xp = q * x + (1 - kq * r) * y + (1 - A) - q * bp
    ghat = bp * (1 - A - q * bp) - j + r * A * tq
    Q = r / cp
    Bp = 2 * q * Q - q - 1
    Chat = q * (q * Q - 1)
    dhat = -2 * Q * (1 - A) - (1 - 4 * Q * q) * bp

    assert_eq_zero(sp.diff(Xp, x) * sp.diff(Yp, y) - sp.diff(Xp, y) * sp.diff(Yp, x) - cp)
    assert_eq_zero(-dx_q + r * dy_q - (Xp * Yp + ghat))
    coords_p = sp.solve([Xp - X, Yp - Y], [x, y])
    pol_p = sp.Poly(sp.factor((q * dx_q + (1 - kq * r) * dy_q).subs(coords_p)), X, Y)
    for mon, coeff in [((2, 0), Q), ((1, 1), Bp), ((0, 2), Chat), ((1, 0), dhat)]:
        assert_same(pol_p.coeff_monomial(mon), coeff)
    assert_eq_zero(
        (-(1 + 2 * Q) * (-dx_q + r * dy_q) - (Bp * Yp**2 + dhat * Yp - (1 + 2 * Q) * ghat)).subs(
            {x: -tq * (1 - A + y)}
        )
    )

    # Step 4 final quadratic identity in (h, q, A)
    hs, As = sp.symbols("hs As")
    Ps = 2 * hs + 3
    g1s = (hs + 1) * (hs + 2) / Ps**2
    us = hs * q / (2 * hs * q + q - 1)
    Cstar = us * (1 - us) / hs
    b1s = g1s / hs - Cstar
    bDs = hs * (1 - As) ** 2 / (hs - (hs + 1) * As)
    rstar = -us / hs
    cstar = 1 + (2 * hs + 1) * rstar
    assert_same(
        Chat.subs(Q, hs + 1) / Bp.subs(Q, hs + 1) ** 2,
        Cstar,
    )
    assert_same(hs * Ps**2 * b1s, (Ps * us - hs - 1) * (Ps * us - hs - 2))
    lhs_step4 = (1 + As) * (g1s / (hs + 1) - us**2 / hs) + b1s * bDs - cstar * (As * us / hs + 1 / Ps)
    rhs_step4 = (
        (Ps * As * us - hs)
        * (Ps * ((2 * hs + 1) * us - hs) * As - 2 * hs * (Ps * us - hs - 1))
        / (hs**2 * Ps**2 * ((hs + 1) * As - hs))
    )
    assert_same(lhs_step4, rhs_step4)

    emit_domain(
        "neg:sinkind_oblique_identities",
        identities=[
            "neg_oblique_p1L_and_residues",
            "pos_oblique_chart_neg:plus",
            "pos_oblique_divergence_line_neg:plusline",
            "step4_factored_quadratic",
        ],
    )


def verify_unit_shell_and_slope_identities() -> None:
    """Verify the shell-mean identity (neg:shell) in Lemma 10.3 (neg:unit) and
    the slope decomposition (neg:cubicforce) in Lemma 10.4 (neg:sink, Step 5).
    """
    a, b, z, X, Y, ell, U, V = sp.symbols("a b z X Y ell U V")
    p1 = 1 + a
    K = 1 + 1 / b
    s0 = lambda t: t * (a - t) / p1
    h_wt = lambda t: (1 + t) ** 2

    mean = (Y * h_wt(b - X) * s0(b - X) + X * h_wt(b + Y) * s0(b + Y)) / (
        Y * h_wt(b - X) + X * h_wt(b + Y)
    )
    bracket = (1 + b) * (2 * a - 1 - 5 * b) + (a - 2 - 4 * b) * (Y - X) - (Y - X) ** 2 - X * Y
    assert_same(mean - s0(b), X * Y * bracket / (p1 * ((1 + b) ** 2 + X * Y)))

    D0 = (1 + z) ** 2 * (a - b - z)
    T = (1 + z) ** 2 / (b - z)
    M0 = (1 + z) ** 2 * z * ((p1 + b) * z - a * b) / (b - z) ** 3
    N = p1 * (a - b) * T + (1 + b) * M0

    y = 1 + 1 / z
    B_s = lambda r_pt: (p1 * r_pt - a * y) / (y - r_pt) ** 2
    actual = y**2 * (p1 * ell + U * B_s(1) + V * B_s(K)) / ((y - 1) * (y - K))
    assert_same(actual, b * (U * D0 + p1 * (ell - U * s0(b)) * T + b * V * M0))

    # Direct rederivation from J = y^(1+a) * (L - U/(y-1) - V/(y-K)) in Lemma 10.3
    y_sym = sp.Symbol("y")
    for (L_val, U_val, V_val), target in [
        ((s0(b), 1, 0), b * D0),
        ((1 / p1, 0, 0), b * T),
        ((a - b, 0, K), b * N),
    ]:
        f_y = L_val - U_val / (y_sym - 1) - V_val / (y_sym - K)
        # J_y / F_y = y^2 * ((1+a)*f_y + y*f_y') / ((y-1)*(y-K))
        j_over_f = (
            y_sym**2 * (p1 * f_y + y_sym * sp.diff(f_y, y_sym)) / ((y_sym - 1) * (y_sym - K))
        )
        assert_same(j_over_f.subs(y_sym, 1 + 1 / z), target)

    emit_domain(
        "neg:unit_shell_and_slope_identities",
        identities=[
            "shell_mean_neg:shell",
            "slope_decomp_neg:cubicforce",
            "rederive_bD0_bT_bN_from_J",
        ],
    )


def verify_power_concavity_signs() -> None:
    """Verify the 9 exact rational positivity tests in Lemma 10.4 (neg:sink, Steps 5 & 7)
    on b = s > 0, 2a = 1 + 5s + j (j > 0) with explicit denominator and closed-face checks.
    """
    a, b, z = sp.symbols("a b z")
    p1 = 1 + a
    D0 = (1 + z) ** 2 * (a - b - z)
    T = (1 + z) ** 2 / (b - z)
    M0 = (1 + z) ** 2 * z * ((p1 + b) * z - a * b) / (b - z) ** 3
    N = p1 * (a - b) * T + (1 + b) * M0
    H = 1 / (z - b) - (a + 2) / z + (a - 2) / (1 + z)

    def L_op(f):
        return sp.factor(sp.diff(f, z, 2) - H * sp.diff(f, z))

    def P_op(f):
        return 3 * f * L_op(f) - 5 * sp.diff(f, z) ** 2

    ring = fmpz_mpoly_ctx.get(["j", "s", "t"])
    j, s, t = ring.gens()
    one = ring.constant(1)
    an, ad = 1 + 5 * s + j, ring.constant(2)

    regions = {
        "outer": ((s * t, 1 + t), (), (a, b, z, 1 + z, b - z)),
        "lower": ((s * an, 2 * ad * (1 + s) * (1 + t) + an), (2,), (a, b, z, 1 + z, b - z)),
        "upper": ((s * an * (1 + t), 2 * ad * (1 + s) + (1 + t) * an), (2,), (a, b, z, 1 + z, b - z)),
        "inner": ((2 * an - (1 + 2 * s) * ad + 3 * t * ad, 3 * ad), (2,), (a, b, z, 1 + z, z - b)),
    }

    def check_expr(expr, region_name: str, label: str) -> None:
        (zn, zd), faces, pos_factors = regions[region_name]
        subs_nd = [(an, ad), (s, one), (zn, zd)]

        # 1. Explicitly check every substitution denominator is strictly positive on closed faces
        for idx, (_, den_i) in enumerate(subs_nd):
            _assert_flint_positive_on_faces(den_i, faces, f"{region_name}:{label}:sub_den_{idx}")

        # 2. Explicitly check every domain/original-denominator factor is strictly positive on closed faces
        for fac in pos_factors:
            fac_flint = _eval_sympy_poly_in_flint(fac, (a, b, z), subs_nd, ring)
            _assert_flint_positive_on_faces(fac_flint, faces, f"{region_name}:{label}:factor_{fac}")

        # 3. Check both numerator and denominator of the factored rational expression have common strict sign
        num_sym, den_sym = sp.factor(expr).as_numer_denom()
        num_flint = _eval_sympy_poly_in_flint(num_sym, (a, b, z), subs_nd, ring)
        den_flint = _eval_sympy_poly_in_flint(den_sym, (a, b, z), subs_nd, ring)
        n_sgn, n_terms = _assert_flint_common_sign(num_flint, faces, f"{region_name}:{label}:numer")
        d_sgn, d_terms = _assert_flint_common_sign(den_flint, faces, f"{region_name}:{label}:denom")
        assert n_sgn == d_sgn, f"{region_name}:{label}: negative sign ({n_sgn} vs {d_sgn})"

        emit_domain(
            f"neg:sink_{region_name}_{label}",
            variables=["j", "s", "t"],
            zero_allowed=["t"] if faces else [],
            substitutions={
                "a": f"({an})/({ad})",
                "b": f"({s})/1",
                "z": f"({zn})/({zd})",
            },
            positive_factors=[str(fac) for fac in pos_factors],
            numer_terms=n_terms,
            denom_terms=d_terms,
        )

    for fname, f_expr in [("D0", D0), ("T", T), ("N", N)]:
        reg_list = ("lower", "upper") if fname == "N" else ("outer",)
        for reg in reg_list:
            check_expr(sp.diff(f_expr, z), reg, f"{fname}_z")
            check_expr(P_op(f_expr - f_expr.subs(z, 0) / 9), reg, f"P_{fname}")

    check_expr(-L_op(D0), "inner", "minus_L_D0")


def run_all() -> None:
    require_assertions()
    verify_oblique_chart_identities()
    verify_unit_shell_and_slope_identities()
    verify_power_concavity_signs()
    print("cert_10_indef_sinks: ALL CHECKS PASSED")


if __name__ == "__main__":
    run_all()
