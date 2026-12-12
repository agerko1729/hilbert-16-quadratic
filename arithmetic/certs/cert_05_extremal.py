"""Exact algebraic certificate for Section 5 (Extremal selection at fixed quadratic part).

Checks selected identities and coefficient inequalities used in Lemmas
ext:fold, ext:coefflimit, ext:compact, ext:variation and ext:rescale.
The paper proves compactness and the return-map variation arguments.

Zero floating-point arithmetic. Fails fast under python -O.
"""
from __future__ import annotations

import pathlib
import sys

if not __debug__:
    raise RuntimeError("Certificates require Python assertions enabled (do not pass -O).")

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from _kernel import (
    assert_eq_zero,
    assert_positive_orthant_sympy,
    assert_same,
    emit_domain,
    require_assertions,
    sp,
)


def verify_normalized_field_and_excursions() -> int:
    """Verify field, residue, Jacobian, mechanical force, and coefficient-limit
    identities for Lemma ext:fold and Lemma ext:coefflimit.
    """
    A, beta, q, alpha, y, x, C, e_sym, j_sym = sp.symbols(
        "A beta q alpha y x C e j", real=True
    )
    a_sc, b_sc = sp.symbols("a_sc b_sc", positive=True)
    A_pos, q_pos = sp.symbols("A_pos q_pos", positive=True)

    k = 1 - q
    t = 1 / (1 + 2 * q)
    g = A * t
    gamma = q * (1 + q) * t**2
    theta = C + gamma / k

    # Interpolated e and j from ext:interpolate
    e_expr = (C + (1 + q) * t**2) * (1 - A) - beta - alpha
    j_expr = (1 + A) * beta - q * g**2 + A * g - C + e_expr

    P = q * x**2 + (1 - A + y) * x + C * y**2 + e_expr * y + j_expr
    Q = x * y + g
    h = (y - A) * (1 + y) / y

    R = C * y**2 + e_expr * y + j_expr - g + (A - 1) * g / y + q * g**2 / y**2
    jac_null = sp.Matrix([P, Q]).jacobian([x, y]).subs(x, -g / y)

    # Mechanical force W = -y^{-q} R / h vs partial fractions in ext:W.
    # Cancel the common factor y^{-q} (positive for y > 0) before rational comparison:
    # -R / h == -gamma * (-y/k + (1-A)/q - A/((1+q)*y)) + y * (-theta + beta/(1+y) + alpha/(y-A))
    F_scaled = -y / k + (1 - A) / q - A / ((1 + q) * y)
    W_scaled_rhs = -gamma * F_scaled + y * (-theta + beta / (1 + y) + alpha / (y - A))

    # Auxiliary scaled parameters beta = b_sc * A, alpha = a_sc * A as in Section 5
    e_sc = e_expr.subs({beta: b_sc * A_pos, alpha: a_sc * A_pos, A: A_pos, q: q_pos})
    j_sc = j_expr.subs({beta: b_sc * A_pos, alpha: a_sc * A_pos, A: A_pos, q: q_pos})
    # The limits of e/A and j/A**2 are coefficients of these polynomials.
    # Use fixed-degree coefficients so the identities cover degree drops.
    e_poly = sp.Poly(e_sc, A_pos)
    j_poly = sp.Poly(j_sc, A_pos)
    assert e_poly.degree() <= 1
    assert j_poly.degree() <= 2
    t_pos = 1 / (1 + 2 * q_pos)
    v_sc = b_sc + (1 + q_pos) * t_pos**2

    identities = {
        "native_force_R": P.subs(x, -g / y) - R,
        "negative_residue_R_minus_1": R.subs(y, -1) - (1 + A) * beta,
        "positive_residue_R_A": R.subs(y, A) + (1 + A) * alpha,
        "divergence_identity": (sp.diff(P, x) + sp.diff(Q, y)) - ((1 + 2 * q) * Q / y + h),
        "nullcline_trace": jac_null.trace() - h,
        "nullcline_determinant": jac_null.det() + y * sp.diff(R, y),
        "mechanical_force_partial_fractions": (-R / h) - W_scaled_rhs,
        "force_derivative_at_A_zero_alpha": (
            sp.diff(R, y).subs({y: A, alpha: 0})
            - (C * (1 + A) + (1 + q) * t**2 * (1 - A) - beta - (A - 1) * g / A**2 - 2 * q * g**2 / A**3)
        ),
        "linear_limit_large_A": e_poly.nth(1) + C + v_sc + a_sc,
        "constant_limit_large_A": j_poly.nth(2) - v_sc,
        "wall_value": q_pos * t_pos**2 - t_pos + v_sc - b_sc,
        "slope_gamma_identity": gamma - (1 - t**2) / 4,
        "C_plus_coeff_decomposition": (C + (1 + q) * t**2) - (theta + (1 + q) * t**2 * (1 - q / k)),
    }

    for name, expr in identities.items():
        assert_eq_zero(expr)

    # Exact orthant positivity checks on 0 < q < 1/3 (write q = u / (3*(1 + u)), u > 0)
    # and p_* < p < 1 (write p = p_* + (1 - p_*) * w / (1 + w), w > 0):
    u, w = sp.symbols("u w", positive=True)
    q_sub = u / (3 * (1 + u))
    k_sub = 1 - q_sub
    p_star_sub = 2 * (1 + k_sub) / 5
    p_sub = p_star_sub + (1 - p_star_sub) * w / (1 + w)

    # 1. 1 - q/k > 0 on 0 < q < 1/3 (gives C + (1+q)t^2 > theta > 0)
    assert_positive_orthant_sympy(1 - q_sub / k_sub, u)
    # 2. p_* > 2/3 on 0 < q < 1/3 (gives A > 2)
    assert_positive_orthant_sympy(p_star_sub - sp.Rational(2, 3), u)
    # 3. D_m = 4*(1 + k - p)^3 / 27 < 32/125 on 0 < q < 1/3, p_* < p < 1
    Dm_sub = sp.Rational(4, 27) * (1 + k_sub - p_sub) ** 3
    assert_positive_orthant_sympy(sp.Rational(32, 125) - Dm_sub, u, w)
    # 4. 125*k/32 > 1 on 0 < q < 1/3 (gives beta >= (1+A)*125*k*theta/32 > (1+A)*theta)
    assert_positive_orthant_sympy(sp.Rational(125, 32) * k_sub - 1, u)

    emit_domain(
        "ext_normalized_field_and_excursions",
        kind="identities_and_orthant_positivity",
        identities=sorted(identities.keys()),
        orthant_checks=[
            "1 - q/k > 0 on 0 < q < 1/3",
            "p_* > 2/3 on 0 < q < 1/3",
            "D_m < 32/125 on 0 < q < 1/3, p_* < p < 1",
            "125*k/32 > 1 on 0 < q < 1/3",
        ],
        domain="Formal rational identities off y=0, y=-1, y=A, q in {-1,-1/2,0,1}; orthant 0 < q < 1/3, p_* < p < 1.",
    )
    return len(identities) + 4


def verify_hemisphere_compactness() -> int:
    """Check the coordinate identities for oblique confinement and the formulas
    for equatorial eigenvalues and corrected divergences in Lemma ext:compact.
    """
    q, m, r, x, y, z, d, E, J, G, nu, v_star = sp.symbols(
        "q m r x y z d E J G nu v_star", real=True
    )
    k = 1 - q
    t = 1 / (1 + 2 * q)
    n = k / q

    c = 1 + (2 * q - 1) * r
    rr = 1 / (m + 2 * k)
    cc = -(m + k) * rr**2
    P_h = q * x**2 + x * y + (k * r**2 - r) * y**2
    Q_h = x * y
    U = r * y
    V = q * (x - r * y)

    # Compactified equatorial vector field derivatives on the equator zeta = 0:
    # With angle = x*Q_h - y*P_h, unit tangent (-y, x), normal N = -x*P_h - y*Q_h,
    # tangential eigenvalue = -y*d(angle)/dx + x*d(angle)/dy,
    # and spherical divergence plus (nu-1)*N equals tangential + nu*normal.
    angle = x * Q_h - y * P_h
    tangential = -y * sp.diff(angle, x) + x * sp.diff(angle, y)
    normal = -x * P_h - y * Q_h

    # Purely rational evaluation at the oblique point (r*v_star, v_star) using
    # the exact algebraic relation v_star^2 * (1 + r^2) = 1 (zero square roots):
    def reduce_vstar(expr):
        poly = sp.Poly(sp.expand(expr), v_star)
        out = sp.Integer(0)
        for (deg,), coeff in poly.terms():
            q_pow, rem = divmod(deg, 2)
            out += coeff * (v_star**rem) / (1 + r**2) ** q_pow
        return sp.cancel(out)

    identities = {
        "oblique_velocity": (
            (P_h + d * x + E * y + J - r * (Q_h + G)).subs(x, z + r * y)
            - (q * z**2 + d * z + J - r * G + (c * z + E + d * r) * y)
        ),
        "saddle_ordinate": r * Q_h - U**2 - (1 + n) * U * V,
        "saddle_abscissa": (q * (P_h - r * Q_h) - V**2 - (1 + m) * U * V).subs(r, rr),
        "tilt_to_root": k * rr**2 - rr - cc,
        "equal_indices_threshold": cc.subs(m, n) + q * (1 + q) * t**2 / k,
        "threshold_root_value": rr.subs(m, n) - q * t / k,
        "angular_derivative": sp.diff(P_h.subs({x: z, y: 1}) - z**2, z).subs(z, r) - (1 - 2 * k * r),
        "horizontal_divergence_correction": (q - k) - (1 - n) * q,
        "oblique_divergence_correction": 1 - 2 * k * rr - rr + (1 - n) * rr - (m - n) * rr,
        # Horizontal equatorial equilibrium (-1, 0, 0)
        "horizontal_equilibrium": angle.subs({x: -1, y: 0}),
        "horizontal_normal_N": normal.subs({x: -1, y: 0}) - q,
        "horizontal_tangential": tangential.subs({x: -1, y: 0}) - (-k),
        "horizontal_B_expression": (tangential + nu * normal).subs({x: -1, y: 0}) - q * (nu - n),
        # Oblique equatorial equilibrium (r*v_star, v_star, 0)
        "oblique_equilibrium": reduce_vstar(angle.subs({x: r * v_star, y: v_star})),
        "oblique_normal_N": reduce_vstar(normal.subs({x: r * v_star, y: v_star}) - (-r * v_star)),
        "oblique_tangential": reduce_vstar(
            tangential.subs({x: r * v_star, y: v_star}) - v_star * (1 - 2 * k * r)
        ),
        "oblique_B_expression": reduce_vstar(
            (tangential + nu * normal).subs({x: r * v_star, y: v_star})
            - v_star * (1 - (2 * k + nu) * r)
        ),
    }

    for name, expr in identities.items():
        assert_eq_zero(expr)

    # Exact orthant positivity checks on 0 < q < 1/3, 0 < r < 1/(2k+n) = qt/k:
    u, s = sp.symbols("u s", positive=True)
    q_sub = u / (3 * (1 + u))
    k_sub = 1 - q_sub
    n_sub = k_sub / q_sub
    r_max = 1 / (2 * k_sub + n_sub)
    r_sub = r_max * s / (1 + s)

    # 1. Slope coefficient 1 + (2q - 1)*r > 0
    assert_positive_orthant_sympy(1 + (2 * q_sub - 1) * r_sub, u, s)
    # 2. Interval (n, 1/r - 2k) is nonempty: 1/r - 2k - n > 0
    assert_positive_orthant_sympy(1 / r_sub - 2 * k_sub - n_sub, u, s)

    emit_domain(
        "ext_hemisphere_compactness",
        kind="identities_and_orthant_positivity",
        identities=sorted(identities.keys()),
        orthant_checks=[
            "1 + (2q - 1)*r > 0 on 0 < q < 1/3, 0 < r < 1/(2k+n)",
            "1/r - 2k > n on 0 < q < 1/3, 0 < r < 1/(2k+n)",
        ],
        domain="Equatorial compactification with C = k*r^2 - r, v_*^2*(1 + r^2) = 1, arbitrary nu; orthant 0 < q < 1/3, 0 < r < qt/k.",
    )
    return len(identities) + 2


def verify_separating_variation_and_rescaling() -> int:
    """Verify the separating variation identity (ext:det), scaled weight derivative,
    coefficient identity used in ext:I, restored parameter derivatives (ext:restored),
    and strict positivity of delta_e for Lemmas ext:variation and ext:rescale.
    """
    x, y, q, A, C, e, j, u = sp.symbols("x y q A C e j u", real=True)
    k = 1 - q
    t = 1 / (1 + 2 * q)
    g = A * t
    d = 1 - A
    P = q * x**2 + (d + y) * x + C * y**2 + e * y + j
    Q = x * y + g
    div_X = sp.diff(P, x) + sp.diff(Q, y)

    R_A = P.subs({x: -t, y: A})
    lam = ((1 + q) * t**2 - j) / A
    B_poly = x * y + C * y**2 + q * t * x + lam * y + (1 + q) * t**2
    X_grad_B = P * sp.diff(B_poly, x) + Q * sp.diff(B_poly, y)
    b_0 = 2 * q * lam - (1 + q) * t

    # Affine variation Y = (-q*x + (1-2q)*C*y, (1+q)*t)
    dd = -q
    de_raw = (1 - 2 * q) * C
    dg = (1 + q) * t
    neg_det_XY = Q * (dd * x + de_raw * y) - P * dg

    # Rescale by the magnitude D_1(u) = 1 + u*dr + O(u^2) of the negative root.
    dr = (dd + (1 + 2 * q) * dg) / (2 - d)
    dA_from_d = d * dr - dd
    Z = k * A - 1 - q
    beta = P.subs({x: g, y: -1}) / (1 + A)
    alpha = -R_A / (1 + A)
    theta = C + q * (1 + q) * t**2 / k
    xi = (1 - 2 * q) * (1 + q) * t**2 / k
    p = A / (1 + A)
    p_star = 2 * (1 + k) / 5

    scale = 1 + u * dr

    def rate(expr):
        return sp.diff(expr, u).subs(u, 0)

    restored_A = rate(1 - (d + u * dd) / scale)
    restored_e = rate((e + u * de_raw) / scale)
    restored_j = rate(j / scale**2)

    # Weight derivative B_0'(y) where B_0(y) = y^(1-2q) / (y - A):
    # Multiply by y^(2q) to compare purely rational expressions.
    B0_deriv_scaled = (1 - 2 * q) / (y - A) - y / (y - A) ** 2

    identities = {
        "affine_variation_det_ext_det": neg_det_XY - (X_grad_B - div_X * B_poly + b_0 * Q - (R_A / A) * y * (1 + y)),
        "negative_root_scale_dr": dr - 1 / (1 + A),
        "positive_root_ratio_dA": dA_from_d + Z / (1 + A),
        "second_constant_consistency": dg - 2 * g * dr - t * dA_from_d,
        "restored_delta_A": restored_A + Z / (1 + A),
        "restored_delta_e": restored_e - ((1 - 2 * q) * C - e / (1 + A)),
        "restored_delta_j": restored_j + 2 * j / (1 + A),
        "bounds_from_e_ext_I": e + (theta + xi) * (A - 1) + beta + alpha,
        "increase_of_e_decomposition": (
            restored_e - (2 * (p - q) * theta + (2 * p - 1 - q) * xi + (beta + alpha) / (1 + A))
        ),
        "minimum_of_2p_minus_1_minus_q": 2 * p_star - 1 - q - 3 * (1 - 3 * q) / 5,
        "weight_B0_derivative": B0_deriv_scaled + (2 * q * y + (1 - 2 * q) * A) / (y - A) ** 2,
    }

    for name, expr in identities.items():
        assert_eq_zero(expr)

    # Exact orthant positivity of delta_e and each summand on 0 < q < 1/3, p_* < p < 1, theta, alpha, beta > 0
    s_q, s_p, th_p, al_p, be_p = sp.symbols("s_q s_p th_p al_p be_p", positive=True)
    q_sub = s_q / (3 * (1 + s_q))
    k_sub = 1 - q_sub
    t_sub = 1 / (1 + 2 * q_sub)
    p_star_sub = 2 * (1 + k_sub) / 5
    p_sub = p_star_sub + (1 - p_star_sub) * s_p / (1 + s_p)
    A_sub = p_sub / (1 - p_sub)
    xi_sub = (1 - 2 * q_sub) * (1 + q_sub) * t_sub**2 / k_sub
    delta_e_sub = 2 * (p_sub - q_sub) * th_p + (2 * p_sub - 1 - q_sub) * xi_sub + (be_p + al_p) / (1 + A_sub)

    assert_positive_orthant_sympy(p_sub - q_sub, s_q, s_p)
    assert_positive_orthant_sympy(2 * p_sub - 1 - q_sub, s_q, s_p)
    assert_positive_orthant_sympy(xi_sub, s_q)
    assert_positive_orthant_sympy(delta_e_sub, s_q, s_p, th_p, al_p, be_p)

    emit_domain(
        "ext_separating_variation_and_rescaling",
        kind="identities_and_orthant_positivity",
        identities=sorted(identities.keys()),
        orthant_checks=[
            "p - q > 0 on 0 < q < 1/3, p_* < p < 1",
            "2*p - 1 - q > 0 on 0 < q < 1/3, p_* < p < 1",
            "xi > 0 on 0 < q < 1/3",
            "delta_e > 0 on 0 < q < 1/3, p_* < p < 1, theta,alpha,beta > 0",
        ],
        domain="Normalized chart (ext:eq) at fixed q, C; orthant 0 < q < 1/3, p_* < p < 1, theta,alpha,beta > 0.",
    )
    return len(identities) + 4


def main() -> None:
    require_assertions()
    n1 = verify_normalized_field_and_excursions()
    n2 = verify_hemisphere_compactness()
    n3 = verify_separating_variation_and_rescaling()
    total = n1 + n2 + n3
    print(f"cert_05_extremal.py: verified all {total} exact identities and orthant positivity checks.")


if __name__ == "__main__":
    main()
