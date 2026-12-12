"""Exact algebraic certificates for Section 14: Force and curvature estimates.

Checks the algebra used in the nine results of Section 14. The tests use
exact rational-function identities, polynomial coefficients and boundary
faces. The force comparisons and the justification of the parameter domains
are given in the manuscript. For each call of from_sympy_field_poly the sign
argument uses the stated positive multiplier.
"""
from __future__ import annotations

from math import factorial
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Certificates require Python assertions enabled (do not pass -O).")

_CERTS_DIR = str(Path(__file__).resolve().parent)
if _CERTS_DIR not in sys.path:
    sys.path.insert(0, _CERTS_DIR)

from _kernel import (
    AXES4,
    Fraction as F,
    IntPoly,
    QQ,
    ZZ,
    assert_positive_intpoly,
    emit_domain,
    from_sympy_field_poly,
    pull_axis,
    require_assertions,
    sympy_field,
)

require_assertions()
assert ZZ.dtype is int


def verify_field_core(sig: int) -> None:
    """Reconstruct slope, normalized force, height-density derivatives, and
    the angular wall identity from the projected quadratic vector field.

    Covers Lemma 14.1 (curv:exterior: curv:commonlambda, curv:commonY,
    curv:wall, curv:wallsize, curv:margin) and the chart force/density
    formulas in Lemma 14.4 (curv:identities: curv:lR, curv:uR).
    """
    assert sig in (1, -1)

    # Directed mechanical reduction identity (checked once at sig == 1).
    if sig == 1:
        _, x, y, Q, t, d, C, e, h, g = sympy_field("x,y,Q,t,d,C,e,h,g", QQ)
        dx = Q * x * x + (d + t * y) * x + C * y * y + e * y + h
        dy = x * y + g
        R = Q * g * g / y**2 - (d + t * y) * g / y + C * y * y + e * y + h
        phi = d + t * y - (1 + 2 * Q) * g / y
        ddy = dy.diff(x) * dx + dy.diff(y) * dy
        assert ddy - (1 + Q) * dy**2 / y == phi * dy + y * R
        emit_domain("directed_mechanical_reduction", kind="identity", domain="y>0")

    _, H, j, Z, B, S, V1 = sympy_field("H,j,Z,B,S,V1", QQ)
    D = H - sig
    Q = 1 + sig * H
    N, m = Z + sig, j + sig
    P = 2 * H + 3 * sig
    gamma = (P * P - 1) / (4 * P * P)
    A_s = j / m
    d_lin, g_const, C_star = -sig * (1 + A_s), -A_s / P, sig * (gamma / H - S)

    def bare(u):
        return Q * g_const**2 / u**2 - (d_lin + sig * u) * g_const / u + C_star * u**2

    # Interpolate e_* y + j_* at the two damping zeros y = A_s and y = 1.
    RA = sig * V1 / m**2
    R1 = -sig * B / m**2
    e_star = (RA - R1 - bare(A_s) + bare(1)) / (A_s - 1)
    assert e_star == (1 + A_s) * ((Q - sig * P) / P**2 - C_star) - (B + V1) / m
    j_star = R1 - bare(1) - e_star

    y = Z / N
    s = Z - j
    J = (y - 1) * (y - A_s)
    phi = d_lin + sig * y - (1 + 2 * Q) * g_const / y
    assert phi == sig * J / y and J == -s / (m * N**2)

    # W = y^(1-Q) * red;  omega_Z = -sig * J * y^(-2-Q) * y_Z.
    red = sig * (bare(y) + e_star * y + j_star) / J
    L_red = -sig * J * y.diff(Z) / y**3  # omega_Z / y^(1-Q)
    lam = (red.diff(Z) + (1 - Q) * y.diff(Z) * red / y) / L_red
    signed_Y = red / (Z * L_red)  # +Y on interior (s>0), -Y on exterior (s<0)
    assert signed_Y == -y**3 * N**2 * red / (Z * J)

    w = -s / j
    d_gap = H - 2 * j
    B0 = d_gap / (P**2 * j**2)
    S0 = (H - j) * B0 / H
    Y0 = w * N * (P - 2 * m - d_gap * w) / P**2
    beta, nu = B - B0, S - S0
    c = H * S - (H - j) * B
    pole = m * (c / s + V1 * N * (j * m + (H + m) * s) / s**3)

    # Equations (curv:commonlambda), (curv:commonY), (curv:uR).
    assert gamma - lam == Z**2 * (B * (D - j - Z) - pole)
    assert -signed_Y == Y0 + m * Z**2 * N / (j * w) * (
        (beta - nu) - beta * j * w / m + V1 * N / (j * w)
    )
    remainder = m**2 * V1 * N**2 * Z**3 / (H * s**3)
    interior_bound = -Y0 + N * Z**2 / H * (beta * (H + j * m / s) - pole)
    assert signed_Y == interior_bound + remainder

    # Logarithmic derivatives of L = |omega_Z|.
    logL_Z = L_red.diff(Z) / L_red + (1 - Q) * y.diff(Z) / y
    M0 = 4 + D / N
    assert -Z * logL_Z == M0 - Z / s
    assert -Z**2 * logL_Z.diff(Z) == -M0 - (M0 - 4) * Z / N + (Z / s) ** 2

    # Angular wall identities (curv:wall), using Z as the free variable v.
    v = Z
    S_wall = (gamma - v * (1 - v)) / H
    assert e_star.diff(S).diff(S) == 0
    e_wall = e_star + e_star.diff(S) * (S_wall - S)
    r_star = -v / H
    k0 = sig * (P * v / H - m / j)
    c_star = sig + (2 * Q - 1) * r_star
    wall_val = c_star * (r_star * A_s - 1 / P) + sig * (1 + A_s) * r_star - e_wall
    assert P**2 * (S_wall - S0) == (P - 3 * m) * k0 / j + H * k0**2
    assert m * wall_val == (beta - (S_wall - S0)) + V1 + j * k0**2 / P**2

    # Auxiliary algebraic checks in Lemma 14.1 Steps 2 and 4.
    if sig == 1:
        _, P_sym = sympy_field("P_sym", QQ)
        assert 45 * (P_sym**2 - 25) - (7 * P_sym - 10) ** 2 == -(2 * P_sym - 35) ** 2
    else:
        _, a_shift = sympy_field("a_shift", QQ)
        a_val = 2 + a_shift
        cubic = a_val**3 + 12 * a_val**2 - 5 * a_val - 20
        assert all(c > 0 for c in cubic.numer.values())

    emit_domain(
        "curv:exterior_field_core",
        sigma=sig,
        section="A_s = j/(j+sigma)",
        identities=["curv:commonlambda", "curv:commonY", "curv:uR", "curv:wall", "H", "H_p"],
        domain="H,j,m,N,P,Z>0, s=Z-j!=0",
    )


def verify_exterior_constants() -> None:
    """Exact rational margins for Lemma 14.1 (curv:margin) and
    Lemma 14.2 Step 1 (curv:incoming: returning speed bound n/W < 5/3).
    """
    a = F(8, 3)
    # Degree-10 Taylor sum plus geometric majorant for exp(8/3).
    exp_upper = sum(a**k / factorial(k) for k in range(11)) + (
        a**11 / factorial(11)
    ) / (1 - a / 12)
    assert exp_upper < 15
    # 2 * int_0^1 u * exp(a*u) du = 2 * ((a-1)*exp(a) + 1) / a^2 < 8.
    assert 2 * ((a - 1) * exp_upper + 1) / a**2 < 8

    # Lower pair: x = w_bar - 3/10 <= 1/10. Retain the dependence
    # of both factors of w_bar^2 (3 - 2 w_bar) on the same parameter.
    _, x = sympy_field("x", QQ)
    w = x + F(3, 10)
    cubic = (4*w**2 - (7*w - 2)**2) * (3 - 2*w)
    cap = F(21, 25) + F(289, 40400)
    assert cap - cubic == 101 * (x - F(17, 2020))**2 + 90 * x**2 * (F(1, 10) - x)
    gap = F(31, 128) - F(6, 25)
    assert gap - cap / 400 > F(1, 14400)
    assert gap - F(17, 7 * 1225) == F(9, 43904) > F(1, 14400)
    assert gap - F(17, 7 * 1125) == F(29, 1008000)

    # Returning-speed integral bound: sqrt(75/2) * (50/(9*375)) * (4*sqrt(8) - 2) < 1,
    # using sqrt(8) < 3 so 4*sqrt(8) - 2 < 10.
    assert F(75, 2) * F(50, 9 * 375) ** 2 * (4 * 3 - 2) ** 2 < 1

    # Force-loss bound in Lemma 14.2 Step 3: 2 * (1 + (25/6)^2 * 23/1000) < 3.
    assert 2 * (1 + F(25, 6) ** 2 * F(23, 1000)) < 3

    emit_domain(
        "curv:exterior_constants",
        kind="exact_rational_bounds",
        exp_8_3_upper=str(exp_upper),
        lower_pair_slope_margin=">1/14400",
        upper_pair_slope_margin=">9/43904",
        labels=["curv:margin", "curv:incoming"],
    )


def verify_exterior_profiles(sig: int) -> None:
    """Pure integer-polynomial verification of the three exterior profile
    inequalities (curv:dF) plus the square-completion and variance identities
    for Lemma 14.2 (curv:incoming, Steps 2--3).
    """
    assert sig in (1, -1)

    if sig == 1:
        # Square completion in signed speed r = -v/W <= 5/3 and endpoint bounds.
        _, x, r = sympy_field("x,r", QQ)
        penalty = x * (1 - 4 * r / 5 + r**2 * x)
        assert penalty == x - F(4, 25) + (x * r - F(2, 5)) ** 2
        endpoint = x * (1 - F(4, 3) + F(25, 9) * x)
        assert endpoint + F(1, 100) == F(25, 9) * (x - F(3, 50)) ** 2
        assert endpoint - (x - F(3, 25)) / 3 == F(25, 9) * (x - F(3, 25)) ** 2

        # Variance correction for U = (W'')^(-1/5).
        _, a, b, r1, s1, t1 = sympy_field("a,b,r1,s1,t1", QQ)
        weights = ((a, r1), (b, s1), (1 - a - b, t1))
        mean = sum(w * z for w, z in weights)
        assert mean**2 == sum(w * (z**2 - (z - mean) ** 2) for w, z in weights)

    _, H, j, w = sympy_field("H,j,w", QQ)
    Z, y = j * (1 - w), 1 - w
    D, m, N, P = H - sig, j + sig, Z + sig, 2 * H + 3 * sig
    d_gap = H - 2 * j
    G = 3 + y / w + D / N
    lam0 = (P**2 - 1) / (4 * P**2) - d_gap * Z**2 * (D - j - Z) / (P**2 * j**2)
    Y0 = w * N * (P - 2 * m - d_gap * w) / P**2

    if sig == 1:
        f1 = Z**2 * (H - 1 - j - Z) / (H - j)
        f2 = m * Z**2 / (j - Z)
        f3 = f2 + 2 * j * m * N * Z**2 * ((H + m) * Z - H * j) / (H * P * (j - Z) ** 3)
        scales = (j**2 / (H - j), m * j, j * m / (H * P))
    else:
        a_u, b_u, z_u = H - 1, j - 1, Z - 1
        f1 = Z**2 * (a_u - b_u - z_u)
        f2 = Z**2 / (b_u - z_u)
        f3 = H * a_u * f2 + j * Z**2 * z_u * ((H + b_u) * z_u - a_u * b_u) / (b_u - z_u) ** 3
        scales = (j**2, j, j / 2)

    h_ax, t_ax, r_ax, _ = AXES4

    def map_to_orthant(p: IntPoly) -> IntPoly:
        # Axes of p before mapping: (0: H, 1: j, 2: w).
        if sig == 1:
            # w = w0 * r / (1+r), w0 = 2(1+j)/(2h+3+2j); j = 2(h-1)s/(5(1+s)); h = 1+t.
            p = pull_axis(p, 2, 2 * (t_ax + 1) * r_ax, (2 * h_ax + 3 + 2 * t_ax) * (1 + r_ax))
            p = pull_axis(p, 1, 2 * (h_ax - 1) * t_ax, 5 * (1 + t_ax))
            return pull_axis(p, 0, 1 + h_ax, IntPoly(1))
        # Upper: w = w0 * r / (1+r), w0 = (j-1)/(p+j-1);
        # b = P(5 + (a+4)s)/(5(a+4)(1+s)), j = 1+b; p = a+1 = 3+t.
        p = pull_axis(p, 2, (t_ax - 1) * r_ax, (h_ax + t_ax - 1) * (1 + r_ax))
        den = 5 * (h_ax + 3) * (1 + t_ax)
        p = pull_axis(p, 1, den + (2 * h_ax - 3) * (5 + (h_ax + 3) * t_ax), den)
        return pull_axis(p, 0, 3 + h_ax, IntPoly(1))

    for i, (f_prof, scale) in enumerate(zip((f1, f2, f3), scales)):
        Af = -y * f_prof.diff(w) / scale
        B_i = Af * w ** (2 * i) / y**2
        b_i = w * N * B_i
        # U = 5 * b_i * d_f,  V = 5 * b_i * U * F_f.
        U = b_i * (G - y * Af.diff(w) / Af)
        V = U * (5 * b_i * G - U) + 5 * y * (U * b_i.diff(w) - b_i * U.diff(w))
        # 500 * P^2 * B_i * b_i * U * [3(6/25 - lam0)*F_f + d_f*(Y0*F_f - 3/25)].
        T = (300 * P**2 * B_i * (F(6, 25) - lam0) + 20 * P**2 * U * Y0 / (w * N)) * V - (
            12 * P**2 * B_i * U**2
        )
        counts = [
            assert_positive_intpoly(map_to_orthant(from_sympy_field_poly(expr)))
            for expr in (B_i, U, 10 * N * B_i - U, 2 * V - U**2, T)
        ]
        emit_domain(
            "curv:incoming_exterior_profile",
            sigma=sig,
            profile=i,
            term_counts=counts,
            tests=["B_i", "U=5*b_i*d_f", "10*N*B_i-U", "2*V-U^2", "tangent"],
            domain=(
                "h>1, 0<j<2(h-1)/5, 0<w<w0"
                if sig == 1
                else "a>2, (2a-1)/(a+4)<b<(2a-1)/5, 0<w<w0"
            ),
        )


def verify_pole_chain() -> None:
    """Verify Lemma 14.3 (curv:criteria) quadratic completion and
    Lemma 14.4 (curv:identities: curv:G, curv:chain) height-derivative identities.
    """
    # Lemma 14.3 (curv:criteria) algebraic step.
    _, lam, Di, Wi, Si, al, x = sympy_field("lam,Di,Wi,Si,al,x", QQ)
    Ci = lam - F(6, 25) + Di * Wi + F(4, 5) * x + Si * x**2
    sub = (1 - al) * (Di * Wi + F(3, 5) * x - x**2)
    assert Ci - sub == (
        lam - F(6, 25) + al * Di * Wi + (1 + 3 * al) * x / 5 + (Si + 1 - al) * x**2
    )

    # Lemma 14.4 (curv:identities): general pole sum R = sum c_d / s^d.
    _, Z, j, s0, c1, c2, c3 = sympy_field("Z,j,s0,c1,c2,c3", QQ)
    s = Z - j
    R = c1 / s + c2 / s**2 + c3 / s**3
    B_prof = Z**2 * (s - s0 + R)
    B1 = B_prof.diff(Z)
    t = 1 + 2 * (s - s0 + R) / Z
    p_star = -R.diff(Z) / t
    Q1 = s * R.diff(Z).diff(Z) / t
    Q2 = -(s**2) * R.diff(Z).diff(Z).diff(Z) / t
    V_star = Z / s
    assert B1 == Z**2 * t * (1 - p_star)
    G = Z * B1.diff(Z) / B1
    G3 = Z**2 * B1.diff(Z).diff(Z) / B1
    assert G == (3 / t + 1 - 4 * p_star + V_star * Q1) / (1 - p_star)
    assert G3 == 2 * G - 2 + (4 * V_star * Q1 - V_star**2 * Q2) / (1 - p_star)

    # Abstract height differentiation d/domega = (1/L) d/dZ for W'' = F0/L.
    _, Z_a, L_a, L1, L2, F0, F1, F2 = sympy_field("Z_a,L_a,L1,L2,F0,F1,F2", QQ)

    def hdiff(expr):
        return (
            expr.diff(Z_a)
            + expr.diff(L_a) * L1
            + expr.diff(L1) * L2
            + expr.diff(F0) * F1
            + expr.diff(F1) * F2
        ) / L_a

    W2 = F0 / L_a
    W3 = hdiff(W2)
    W4 = hdiff(W3)
    G_a, G3_a = Z_a * F1 / F0, Z_a**2 * F2 / F0
    H_a, Hp_a = -Z_a * L1 / L_a, Z_a**2 * ((L1 / L_a) ** 2 - L2 / L_a)
    assert Z_a * L_a * W3 / W2 == G_a + H_a
    assert W2 * W4 / W3**2 == (G3_a + 3 * H_a * G_a + 2 * H_a**2 + Hp_a) / (G_a + H_a) ** 2

    emit_domain(
        "curv:identities_pole_chain",
        kind="identity",
        labels=["curv:criteria", "curv:G", "curv:chain"],
        domain="Rising branch s>0, t>0, 0<p_*<1, L>0, W''>0, W'''>0",
    )


def verify_lower_discriminant(high: bool) -> None:
    """Pure integer-polynomial certificate for Lemma 14.5 (curv:lower).

    Uses a single positive alpha on both 0 < t <= 1 (high=False) and
    t >= 1 (high=True). Clears explicitly positive multipliers
    b = 4(9-U)(1+Z), sigma = 2(1+Z)qt(1-c), L_sc = 2h(1-q)^2 t(1-c).
    """
    _, q, y, n, Z = sympy_field("q,y,n,Z", QQ)
    k = y if high else 0
    t = 1 + 2 * q * k if high else y
    c = n / t if high else n
    s = Z * q
    nu = t * c
    j = Z * (1 - q)
    s0 = s + (1 - t) * Z / 2 + s * nu
    h = 1 + 2 * j + s0
    P, z = 2 * h + 3, 1 + Z

    # Positive parameter alpha = a_num / b_den in (0, 1).
    U = t + (3 * q - t) * k
    V = t + (3 - 2 * q) * k
    a_num = (3 - U) * (4 + (4 - V) * Z)
    b_den = 4 * (9 - U) * z
    alpha = a_num / b_den

    M0 = 4 + (h - 1) / z
    H = M0 - 1 / q
    Hp = -M0 - (M0 - 4) * Z / z + 1 / q**2
    G0 = (3 / t + 1 - 4 * c + 2 * c / q) / (1 - c)
    g = H + G0
    w_corr = (4 - 3 / q) * 2 * c / (q * (1 - c))

    # Derive K and Y_* from (curv:uR) with R = s * nu and positive remainder dropped.
    ell_star = (h - 2 * j) / j**2
    K = z * Z**2 * (h + j * (1 + j) / s - s * nu) / h
    assert K == z * Z**2 * (z + (1 - t) * Z * q / 2) / (q * h)
    Y_ref = (s / j) * z * (P - 2 * (1 + j) + (h - 2 * j) * s / j)
    Y_star = Y_ref - ell_star * z * Z**2 * s * nu / h
    assert Y_star == z * q / (1 - q) * (1 + h + (1 + s0) * (1 - Z * nu / h) / (1 - q))

    # Positive scale factors sigma = 2*(1+Z)*q*t*(1-c) and L_sc = 2*h*(1-q)^2*t*(1-c).
    sigma = 2 * z * q * t * (1 - c)
    L_sc = 2 * h * (1 - q) ** 2 * t * (1 - c)

    # Verify exact algebraic match of I0, I1, I2 with the definition of I(d) in the text:
    # I(d) = (7 - alpha)(g + d)^2 - 5[2(G0+d) - 2 + w_corr + d + 3H(G0+d) + 2H^2 + Hp].
    I2_rat = 7 - alpha
    I1_rat = 2 * (7 - alpha) * g - 15 * (H + 1)
    I0_rat = (7 - alpha) * g**2 - 5 * (2 * G0 - 2 + w_corr + 3 * H * G0 + 2 * H**2 + Hp)

    A_p = from_sympy_field_poly(a_num)
    B_p = from_sympy_field_poly(b_den)
    F0 = from_sympy_field_poly(sigma * g)
    I2 = 7 * B_p - A_p
    I1 = 2 * I2 * F0 - 15 * B_p * from_sympy_field_poly(sigma * (H + 1))
    I0 = I2 * F0**2 - 5 * B_p * from_sympy_field_poly(
        sigma**2 * (2 * G0 - 2 + w_corr + 3 * H * G0 + 2 * H**2 + Hp)
    )
    assert I2 == from_sympy_field_poly(b_den * I2_rat)
    assert I1 == from_sympy_field_poly(b_den * sigma * I1_rat)
    assert I0 == from_sympy_field_poly(b_den * sigma**2 * I0_rat)

    # Control of coefficient of P^2 ell - ell_* > 0: alpha*g*K/5 - Z^3*(1-t)/2 > 0.
    L0 = 10 * sigma * q * h / (Z**2 * z)
    ctrl = A_p * from_sympy_field_poly(L0 * g * K / 5) - B_p * from_sympy_field_poly(
        L0 * Z**3 * (1 - t) / 2
    )

    # Factor J(d) scaled by 100 * L_sc * b_den, factor I(d) scaled by b_den * sigma^2.
    M_p = A_p * from_sympy_field_poly(20 * L_sc * Y_star / sigma)
    N_p = (
        B_p * from_sympy_field_poly(L_sc * (P**2 - 25 - 50 * Z**3 * (1 - t) * ell_star))
        + M_p * F0
    )
    cost = from_sympy_field_poly(L_sc * P**2) * (B_p + 3 * A_p) ** 2

    # Six tests: control, I(0), I'(0), constant, linear, quadratic in sigma*d.
    tests = [
        ctrl,
        I0,
        I1,
        N_p * I0 - cost * F0**2,
        N_p * I1 + M_p * I0 - 2 * cost * F0,
        N_p * I2 + M_p * I1 - cost,
    ]
    x_ax, y_ax, v_ax, _ = AXES4
    counts: list[int] = []
    for idx, p in enumerate(tests):
        if not high:
            # q = (t+x)/(3+2tc+x), t = 1/(1+y), c = v/(1+v).
            p = pull_axis(p, 0, y_ax + x_ax, 3 + 2 * y_ax * v_ax + x_ax)
            p = pull_axis(p, 1, IntPoly(1), 1 + y_ax)
            p = pull_axis(p, 2, v_ax, 1 + v_ax)
        else:
            # nu = (1-k)^2 v / ((1+3k)(1+v)), q = (1+x)/(3-2k+x), k = y/(1+y).
            p = pull_axis(p, 2, v_ax * (1 - y_ax) ** 2, (1 + v_ax) * (1 + 3 * y_ax))
            p = pull_axis(p, 0, 1 + x_ax, 3 - 2 * y_ax + x_ax)
            p = pull_axis(p, 1, y_ax, 1 + y_ax)

        if high and idx == 3:
            # Split out Z-independent terms of x-degrees 0 and 1: C + x*L.
            # With M = 8*(1+4*y)*(1+v) > 0, rewrite
            #   p = (p - C - x*L) + (M*C + (y-1)*v*L)/M + (x - (y-1)*v/M)*L.
            # Since x > (y-1)*v/M on y >= 0 and L >= 0 on y = 0, strict positivity of the
            # first two summands on the closed face y = 0 suffices for p > 0.
            C_poly = IntPoly({(0, b, c_e, 0): val for (a_e, b, c_e, d_e), val in p.items() if a_e == 0 and d_e == 0})
            L_poly = IntPoly({(0, b, c_e, 0): val for (a_e, b, c_e, d_e), val in p.items() if a_e == 1 and d_e == 0})
            assert_positive_intpoly(L_poly)
            counts.append(assert_positive_intpoly(p - C_poly - x_ax * L_poly, faces=(1,)))
            counts.append(
                assert_positive_intpoly(
                    8 * (1 + 4 * y_ax) * (1 + v_ax) * C_poly + (y_ax - 1) * v_ax * L_poly,
                    faces=(1,),
                )
            )
        else:
            counts.append(assert_positive_intpoly(p, faces=(1,)))

    emit_domain(
        "curv:lower_discriminant",
        regime="t>=1" if high else "0<t<=1",
        coordinates="Z,x,v>0, y>=0 (face y=0 corresponds to t=1)",
        tests="control, I(0), I'(0), constant (split as C+xL if t>=1), linear, quadratic",
        term_counts=counts,
    )


def verify_upper_identities() -> None:
    """Verify exact identities for Lemma 14.6 (curv:upper):
    transition curve, upper force/slope reduction (curv:upperA),
    quadratic reduction (curv:uppoly), and far-branch regrouping (s >= s0).
    """
    # 1. Transition-curve identities and parameter margins.
    _, u, v, q = sympy_field("u,v,q", QQ)

    def F_star(w):
        return w * (3 - 2 * w) / (2 - w)

    def crit(q_arg):
        return F_star((2 + 5 * q_arg) / 7)

    assert 2 - F_star(v).diff(v) == 2 / (2 - v) ** 2
    cut = 7 * (12 - 5 * q) * (5 * q - 2 - crit(q))
    assert cut == -125 * q**2 + 425 * q - 202
    assert (cut - F(2, 49)).evaluate(q, QQ(4, 7)) == 0
    assert 425 - 250 * F(3, 5) > 0

    q_u = u / (1 + u)
    bound = 3 * q_u / crit(q_u) - 1
    assert bound == (98 * u**2 + 119 * u - 34) / ((2 + 7 * u) * (17 + 7 * u))
    assert 5 * (2 + 7 * u) * (17 + 7 * u) * (
        bound - 12 * (4 * u - 1) / (5 * (2 + 7 * u))
    ) == 154 * u**2 - 137 * u + 34
    assert 137**2 - 4 * 154 * 34 < 0
    assert (1 + u) * (1 - 2 * v / (1 + u) - crit(q_u)) / 2 == 25 / (84 + 49 * u) - v
    assert F(4, 9) + F(2, 3) * (F(3, 10) + F(2, 25)) + F(4, 25) == F(193, 225) < 1
    # Bound (1-sqrt(k))^2 <= (1-k)^2 / (1+3k) used in Lemma 14.5 (with v = sqrt(k)).
    assert (1 - v**2) ** 2 - (1 - v) ** 2 * (1 + 3 * v**2) == 2 * v * (1 - v) ** 3

    # 2. Combined slope + force decomposition (curv:upperA).
    _, j, s, a, T, R, ag = sympy_field("j,s,a,T,R,ag", QQ)
    Z, b = j + s, j - 1
    q_s, u_s, z = s / Z, s / j, Z - 1
    p, P = a + 1, 2 * a - 1
    s0 = a - 2 * b
    tau = 1 + 2 * (s - s0) / Z
    T0 = (s0 - 1) / j**2
    E = (a - 3) * (a + 2) / 25 - T0 * Z**2 * (s0 - s)
    N = ag * z * (p * q_s + (1 - q_s) * b) / (5 * p) - q_s * Z * (1 - tau) / 2
    Y0 = u_s * z * (P - 2 * b + (s0 - 1) * u_s)
    Y_min = Y0 + z * Z**2 / p * ((T - T0) * (p + j * b / s) - T * R)
    # P^2 * (lambda - 6/25 + ag * Y_min / (5*P^2)) = P^2/100 - 1/4 + T*Z^2*(s-s0+R) + ag*Y_min/5.
    S_comb = P**2 / 100 - QQ(1, 4) + T * Z**2 * (s - s0 + R) + ag * Y_min / 5
    assert S_comb == (
        E + ag * Y0 / 5 + (T - T0) * Z**2 * N / q_s + T * Z**2 * R * (1 - ag * z / (5 * p))
    )

    # 3. Quadratic lower bound for q*(1+x)^2*(S_i + 1 - alpha) in (curv:uppoly).
    _, g_u, x_u, M0_u, D_u, q_p, al_u = sympy_field("g_u,x_u,M0_u,D_u,q_p,al_u", QQ)
    H_u, Hp_u = M0_u - 1 / q_p, -M0_u - D_u + 1 / q_p**2
    f_u = g_u * (1 + x_u)
    G_u = f_u - H_u
    val_u = (7 - al_u) - 5 * (2 * G_u - 2 + 3 * H_u * G_u + 2 * H_u**2 + Hp_u) / f_u**2
    h_q = (7 - al_u) * q_p
    h1_q = h_q + 5 * (3 - q_p * (3 * M0_u + 2)) / (2 * g_u)
    h0_q = h_q + 5 * (
        3 - (2 * M0_u + 2) / g_u + q_p * ((M0_u**2 + 3 * M0_u + 2 + D_u) / g_u - 3 * M0_u - 2)
    ) / g_u
    assert q_p * (1 + x_u) ** 2 * val_u == h0_q + 2 * h1_q * x_u + h_q * x_u**2

    # 4. Force regrouping identities for m (s <= s0) and for the far branch (s >= s0).
    _, s_f, s0_f, j_f, T_f, R_f = sympy_field("s_f,s0_f,j_f,T_f,R_f", QQ)
    b_f = j_f - 1
    a_f = s0_f + 2 * b_f
    p_f, P_f, Z_f, z_f = a_f + 1, 2 * a_f - 1, j_f + s_f, b_f + s_f
    T0_f = (s0_f - 1) / j_f**2
    Y0_f = (s_f / j_f) * z_f * (P_f - 2 * b_f + (s0_f - 1) * s_f / j_f)
    Y_f = Y0_f + (T_f - T0_f) * z_f * Z_f**2 * (1 + j_f * b_f / (p_f * s_f)) - (
        T_f * z_f * Z_f**2 * R_f / p_f
    )
    assert Y_f - (Y0_f - T0_f * z_f * Z_f**2 * s_f / p_f) == (
        z_f * Z_f**2 * ((T_f - T0_f) * (p_f - s_f + j_f * b_f / s_f) + T_f * (s_f - R_f)) / p_f
    )
    assert Y_f - z_f * s_f * (P_f - 2 * b_f) / j_f == (
        z_f * (T_f - T0_f) * (Z_f**2 * (1 + j_f * b_f / (p_f * s_f)) - s_f**2)
        + z_f * T_f * (s_f**2 - Z_f**2 * R_f / p_f)
    )
    assert 4 * p_f * s0_f - (j_f + s0_f) ** 2 == 3 * s0_f**2 - 4 * s0_f + j_f * (6 * s0_f - j_f)
    assert (s_f**3 / Z_f**2).diff(s_f) == s_f**2 * (3 * j_f + s_f) / Z_f**3
    assert -F(1, 4) + F(5, 9) * F(15, 16) == F(13, 48)

    emit_domain(
        "curv:upper_identities",
        kind="identities",
        labels=["curv:transition", "curv:upperA", "curv:uppoly", "curv:late"],
        domain="j>3/2, a>2, s>0; far branch s>=s0>j/2 with 4*s*R<s0^2",
    )


def verify_upper_discriminant(high: bool) -> None:
    """Pure integer-polynomial certificate for Lemma 14.6 (curv:upper) up to
    the transition (curv:transition), covering 0 < u <= 1/4 (high=False) and
    1/4 <= u < 4/3 (high=True) with zero interval subdivision.
    """
    _, B, u, v, c = sympy_field("B,u,v,c", QQ)
    j = 1 / (1 - B)
    q = u / (1 + u)
    k = 3 - v
    s, s0, b = j * u, j * (1 + u * v) / 2, B * j
    a = s0 + 2 * b
    p, P, Z, z = a + 1, 2 * a - 1, j + s, b + s
    T0 = (s0 - 1) / j**2
    T1 = 3 * a * (a - 2) * b / (4 * p**2 * (b * (a - b) + s**2))
    Y0 = u * z * (P - 2 * b + (s0 - 1) * u)
    M0 = 4 + (a + 2) / z
    g = 1 + M0 + c
    tau = q * k
    assert tau == 1 - 2 * (s0 - s) / Z

    # alpha = r_num / B1,  w = min(q, 1/5),  eta in (0, 193/225].
    r_num, B1 = (2 - B, 5 + B * 0) if high else (1 + u - (3 * B - 1) * u, 3 * (1 + u))
    alpha = r_num / B1
    w = F(1, 5) if high else q
    eta = (3 - v) * ((1 - B) ** 2 + 2 * (1 - B) * w * (v + w) + 20 * w**3) / 3

    E = (a - 3) * (a + 2) / 25 - T0 * Z**2 * (s0 - s)
    N = alpha * g * z / (5 * p) * (p * q + (1 - q) * b) - q * Z * (1 - tau) / 2
    A_zero = (E + alpha * g * Y0 / 5) / P**2  # evaluated at beta = 0
    m_lb = alpha * g * (Y0 - T0 * z * Z**2 * s / p) / (5 * P**2 * q)
    h = (7 - alpha) * q
    h1 = h + 5 * (3 - q * (3 * M0 + 2)) / (2 * g)
    C_star = M0**2 + 3 * M0 + 2 + (M0 - 4) * Z / z
    h0 = h + 5 * (3 - (2 * M0 + 2) / g + q * (C_star / g - 3 * M0 - 2)) / g

    # Explicitly positive scale factors (no reduced-denominator sign assumptions).
    pi_sc, G_sc = 2 * p / j, 2 * z * g / j
    D_sc = 2 * (b * (a - b) + s**2) / j**2
    increment = from_sympy_field_poly(2 * pi_sc**2 * D_sc * j * (T1 - T0))
    cap = from_sympy_field_poly(2 * B1 * (5 * p - alpha * g * z) / j)
    N0 = from_sympy_field_poly(10 * B1 * pi_sc * (Z / j) * N / j)
    M_p = from_sympy_field_poly(20 * B1 * pi_sc * (P / j) ** 2 * m_lb / (Z / j))
    F0 = from_sympy_field_poly(100 * B1 * (P / j) ** 2 * A_zero / (q * (Z / j)))
    H0 = from_sympy_field_poly(B1 * (Z / j) * G_sc**2 * h0)
    H1 = from_sympy_field_poly(2 * B1 * (Z / j) * G_sc * h1)
    H2 = from_sympy_field_poly(B1 * (Z / j) * h)
    cost = from_sympy_field_poly((B1 + 3 * r_num) ** 2 * (P / j) ** 2)

    eta_den_rat = 375 + B * 0 if high else 3 * (1 + u) ** 3
    eta_den = from_sympy_field_poly(eta_den_rat)
    eta_num = from_sympy_field_poly(eta * eta_den_rat)

    pi_p, G_p, D_p, U_p, Z_p = map(from_sympy_field_poly, (pi_sc, G_sc, D_sc, u, Z / j))
    # Linear and quadratic coefficients at beta = 0; constant term at beta = eta*(T1 - T0).
    c0_zero = F0 * H0 - cost * G_p**2
    c1 = pi_p * G_p * F0 * H1 + 5 * M_p * H0 - 2 * pi_p * cost * G_p**2
    c2 = pi_p * H2 * G_p * F0 + 5 * M_p * H1 - pi_p * cost * G_p
    c0 = eta_den * pi_p**3 * D_p * U_p**2 * c0_zero + 5 * eta_num * Z_p**2 * N0 * H0 * increment

    x_ax, y_ax, _, zp_ax = AXES4
    counts: list[int] = []
    for expr in (cap, N0, M_p, H0, H1, c1, c2, c0):
        if high:
            M1 = 5 * (2 + 7 * y_ax)
            R_sub = 12 * (4 * y_ax - 1) + zp_ax
            expr = pull_axis(expr, 3, 24 * R_sub * (1 + y_ax), 24 * y_ax * M1 + R_sub * (1 + y_ax))
            expr = pull_axis(expr, 2, 3 * R_sub, M1 + R_sub)
        else:
            expr = pull_axis(expr, 3, 24 * zp_ax, 24 + zp_ax)
            expr = pull_axis(expr, 2, 3 * y_ax * zp_ax, 1 + y_ax + y_ax * zp_ax)
        expr = pull_axis(expr, 0, 1 + 3 * x_ax, 3 + 3 * x_ax)
        expr = (
            pull_axis(expr, 1, 1 + 4 * y_ax, 4 + 3 * y_ax)
            if high
            else pull_axis(expr, 1, IntPoly(1), 4 + 4 * y_ax)
        )
        counts.append(assert_positive_intpoly(expr, faces=(0, 1, 2, 3)))

    emit_domain(
        "curv:upper_discriminant",
        regime="1/4<=u<4/3" if high else "0<u<=1/4",
        coordinates="x,y,z'>=0; simultaneous lower endpoint x=y=z'=0 certified",
        tests="5p-alpha*g*z, N, m, h0, h1, linear, quadratic, constant",
        term_counts=counts,
    )


def verify_upper_late() -> None:
    """Positive polynomial for Lemma 14.6 beyond the transition, s <= s0.

    The polynomial checks R_excess > 0 on the full nonnegative orthant.
    To conclude A > 3/250 the proof uses 2*s0 > j, equivalently P > 5*b.
    """
    _, x, y, zp = sympy_field("x,y,zp", QQ)
    u = x + F(1, 4)
    V = y / (3 * (1 + y))
    r = F(2, 3) - zp
    j = 1 / r
    s, s0, b = j * u, j * (u + V), j - 1
    a = s0 + 2 * b
    p, P, Z, z = a + 1, 2 * a - 1, j + s, b + s
    q = s / Z
    g = 5 + (a + 2) / z
    Y0 = u * z * (P - 2 * b + (s0 - 1) * u)
    E = (a - 3) * (a + 2) / 25 - (s0 - 1) * Z**2 * (s0 - s) / j**2
    N = g * z * (p * q + (1 - q) * b) / (10 * p) - q * (s0 - s)
    A = (E + g * Y0 / 10) / P**2
    H_star = g * z / j

    assert H_star == 7 + 6 * u + V - 5 * r
    assert H_star == F(31, 6) + 6 * x + V + 5 * zp
    assert 2 * (u + V) - 1 == (2 * s0 - j) / j == (P - 5 * b) / j
    assert (7 * p - g * z) / j == 5 * (V + 1) + (p - 1) / j
    assert N / (q * j) == H_star * (1 + b / (p * u)) / 10 - V

    R_excess = 10 * (P / j) ** 2 * (A - F(3, 250)) - H_star * u * (2 * (u + V) - 1)
    out = from_sympy_field_poly(28800 * (1 + y) ** 2 * R_excess)
    n_terms = assert_positive_intpoly(out, faces=(0, 1, 2))
    assert n_terms == 36 and out[(0, 0, 0, 0)] == 541

    emit_domain(
        "curv:upper_late",
        terms=n_terms,
        constant_term=out[(0, 0, 0, 0)],
        alpha="1/2",
        domain="s<=s0, u>=1/4, 0<=V=(s0-s)/j<1/3, 0<1/j<2/3, 2*s0>j (P>5*b)",
        polynomial="10*(P/j)^2*(A-3/250) - H_star*u*(2*s0/j-1) > 0",
        result="A > 3/250 > 1/100",
    )


def verify_interior_speed() -> None:
    """Exact algebraic certificate for Lemma 14.8 (curv:speed):
    interior force/primitive profiles (both charts), first-zero derivatives,
    beta-integral evaluation, rational bounds, and energy identity.
    """
    # 1. Both chart force/primitive profiles (sig = 1 lower, sig = -1 upper).
    for sig in (1, -1):
        _, Z, j, B, S, V1, H, v = sympy_field("Z,j,B,S,V1,H,v", QQ)
        s, m, N, D = Z - j, j + sig, Z + sig, H - sig
        y = Z / N
        if sig == 1:
            A, h = j / m, H
            a_r, b_r = V1 / (m * S), B / (m * S)
            phi = 1 / h - (1 + A) / ((h + 1) * y) + A / ((h + 2) * y**2)
            f = S * (-1 + a_r / (A - y) + b_r / (1 - y))
            assert 1 / h - (1 + A) / (h + 1) + A / (h + 2) == (h * (1 - A) + 2) / (
                h * (h + 1) * (h + 2)
            )
        else:
            K, a_u, p_u = j / m, H - 1, H
            U_r, V_r = B / m, V1 / m
            phi = 1 / p_u - (1 + K) / (a_u * y) + K / ((a_u - 1) * y**2)
            f = -S + U_r / (y - 1) + V_r / (y - K)
            assert 1 / p_u - (1 + K) / a_u + K / (a_u - 1) == (K * p_u - (a_u - 1)) / (
                a_u * (a_u - 1) * p_u
            )

        power_logdiff = -sig * H * y.diff(Z) / y
        assert power_logdiff == -H / (Z * N)
        density = phi.diff(Z) + power_logdiff * phi
        assert density == s / (m * N * Z**3)
        C_val = -(f.diff(Z) + power_logdiff * f) / (B * Z**2 * density)
        c = H * S - (H - j) * B
        R = (m / B) * (c / s + V1 * N * (j * m + (H + m) * s) / s**3)
        assert C_val == D - j - Z - R
        assert R == (m / B) * (
            (c + V1 * (H + m)) / s
            + V1 * m * (j + H + m) / s**2
            + V1 * j * m**2 / s**3
        )
        assert (Z**2 * C_val).diff(Z) == 2 * Z * C_val - Z**2 * (1 + R.diff(Z))
        assert D - 2 * Z - C_val == R - s

        T_fn = N - m * S / B - m * V1 * N / (B * s)
        cT = 1 + m * m * V1 / (B * s**2)
        assert f == B * T_fn / m
        assert T_fn.diff(Z) == cT and cT.diff(Z) == -2 * m * m * V1 / (B * s**3)
        assert T_fn * H == cT * Z * N + s * C_val
        q = s / Z
        assert f / (B * Z**2 * C_val * density * Z) == (1 + cT * N / (q * C_val)) * N / H

        X = Z / (1 - v)
        assert (1 + sig / X) / (1 + sig / Z) == 1 - sig * v / N
        assert density * N / Z == s / (m * Z**4)
        assert q * (X - j) * X.diff(v) / X**4 / (s / Z**3) == (1 - v) * (q * (1 - v) + v)

        emit_domain(
            "curv:speed_profile",
            sigma=sig,
            kind="identity",
            domain="Z>j, N=Z+sigma>0, m=j+sigma>0, C>0, 0<=v<1",
        )

    # 2. First-zero derivative identities.
    _, p, n, W, lam, I_int, lprime = sympy_field("p,n,W,lam,I_int,lprime", QQ)
    m_i = 1 - (p - n) * W / (p * n)

    def hderiv(expr, force):
        return (
            expr.diff(p) * (-1 - force / p)
            + expr.diff(n) * (1 - force / n)
            + expr.diff(W) * lam
            + expr.diff(lam) * lprime
            - expr.diff(I_int) * force
        )

    assert hderiv(n / p, W) == (p + n) * m_i / p**2
    assert -hderiv(p * n, W) == 2 * W - (p - n) * m_i
    W0 = p * n / (p - n)
    mp_zero = -lam * (1 / n - 1 / p) + W0 * ((1 - W0 / n) / n**2 - (-1 - W0 / p) / p**2)
    assert mp_zero == -lam / W0 - W0 / (p * n)
    assert hderiv(W**2 + 2 * lam * I_int, W) == 2 * lprime * I_int

    # 3. Beta integrals, rational bounds, and energy identity.
    _, u, eta, A1, q, G_v, phi_v, phi_inf, rho, x = sympy_field(
        "u,eta,A1,q,G_v,phi_v,phi_inf,rho,x", QQ
    )
    v = eta * u / (1 - (1 - eta) * u)
    kernel = v.diff(u) / (1 + (1 / eta - 1) * v) ** 4
    for deg in range(3):
        assert kernel * v**deg * (1 - v) ** (2 - deg) == eta ** (deg + 1) * u**deg * (1 - u) ** (
            2 - deg
        )
    assert 1 - F(2, 2) + F(1, 3) == F(1, 3)
    assert F(1, 2) - F(1, 3) == F(1, 6)
    z = A1 * eta
    assert 2 * A1 * (q * eta / 3 + (1 + q * A1) * eta**2 / 6 + A1 * eta**3 / 3) == (
        q * (2 * z + z * z) / 3 + z * eta * (1 + 2 * z) / 3
    )

    # Lower bound check: x < 5/4, q,eta < 1 => RHS < q + 29/16 < q + 2 < q + N/C.
    r_lo = 4 * F(5, 2) / (3 + 5)
    assert r_lo == F(5, 4)
    assert 0 < (2 * r_lo + r_lo * r_lo) / 3 - 1
    assert (2 * r_lo + r_lo * r_lo) / 3 - 1 + r_lo * (1 + 2 * r_lo) / 3 == F(29, 16) < 2

    # Upper bound check: x < 3/2, eta < 1 - x/2 => RHS < 7q/4 + 2/3 < q + 2/3 + 4q/3.
    assert 4 * F(11, 2) / (4 + 11) < F(3, 2)
    r_hi = F(3, 2)
    assert (2 * r_hi + r_hi * r_hi) / 3 == F(7, 4) < 1 + F(4, 3)
    assert x * (1 - x / 2) == (1 - (x - 1) ** 2) / 2
    assert F(1, 2) * (1 + 2 * r_hi) / 3 == F(2, 3)

    # Energy identity restoring affine force.
    assert (G_v + rho * phi_v) ** 2 - (1 - rho) * (
        G_v**2 + rho * (phi_inf**2 - phi_v**2)
    ) == rho * ((G_v + phi_v) ** 2 - (1 - rho) * phi_inf**2)

    emit_domain(
        "curv:speed_integrals",
        kind="identities_and_rational_bounds",
        domain="p>n>0, 0<=u<=1, 0<eta,q,rho<1; lower x<5/4; upper x<3/2, eta<1-x/2",
    )


def verify_additional_stationary() -> None:
    """Exact algebraic and rational-bound certificate for Lemma 14.9
    (curv:bump and curv:deficit): earlier stationary points in the lower pair.
    """
    _, u = sympy_field("u", QQ)
    D_u = 3 * u + 4 + 3 / (u - 2)
    assert D_u - 16 == 3 * (u - 3) ** 2 / (u - 2)

    def excess(r):
        return u**2 / (u - 1) * (2 - (5 + 3 * u) * r) - 8 + 47 * r

    assert excess(0) == 2 * (u - 2) ** 2 / (u - 1)
    assert excess(1 / D_u) == 3 * (u - 3) ** 2 / D_u
    assert 36 - 384 * F(1, 16) > 0 and 36 * F(1, 29) - 192 * F(1, 29) ** 2 > 1
    # Explicit intermediate bound for 2*j*(h+1+j)/(h*P) with j < h/29, P = 2h+3:
    # 15*P - 29*(h+1+j) = (h - 29*j) + 16 > 0 => (h+1+j)/P < 15/29 => 2*j*(h+1+j)/(h*P) < 30/29^2 < 1/25.
    _, h_sym, j_sym = sympy_field("h_sym,j_sym", QQ)
    P_sym = 2 * h_sym + 3
    assert 15 * P_sym - 29 * (h_sym + 1 + j_sym) == (h_sym - 29 * j_sym) + 16
    assert F(30, 29**2) < F(1, 25)
    assert F(9, 25) * (F(27, 29) + F(5, 2) * F(25, 26) * F(185, 29)) > F(29, 5)

    d_max = F(2, 25)
    assert F(29, 5) * d_max * (1 + 27 * d_max / 29) > (4 + 5 * d_max + d_max**2) / 9
    assert F(29, 5) > F(5, 9) and F(27, 5) > F(1, 9)
    assert F(29, 5) > (5 + d_max) / 25 + (5 + 2 * d_max) ** 2 / 10

    # Cut position test on 0 < u <= 6.
    def slope_lb(r):
        return (1 + u) ** 2 * ((8 - 47 * r) / u - 1 + (2 + u) * r)

    assert u * (slope_lb(0) - 16) == 8 - u + u**2 * (6 - u)
    assert 29 * u * (slope_lb(QQ(1, 29)) - 16) == 185 - 121 * u + u**2 * (132 - 25 * u + u**2)
    assert 132 - 25 * 5 + 5**2 == 32 and 132 - 25 * 6 + 6**2 == 18
    assert 121**2 < 4 * 32 * 185
    assert 185 - 121 * 5 + 18 * 5**2 > 0 and 2 * 18 * 5 > 121

    # Partial-duration rational bounds on low-slope cuts.
    h_max, j_max, v_max = 1 + d_max, d_max / 29, F(3, 20)
    assert j_max + F(1, 7) < v_max and 1 + F(16, 49) < F(4, 3) and 4 * d_max / 3 < 1 - v_max
    assert 25 * (29 + 27 * u) - (5 + 2 * u) ** 2 * (29 + u) == u * (70 - 136 * u - 4 * u**2)
    assert 70 - 136 * d_max - 4 * d_max**2 > 0
    assert v_max + 4 * (1 - F(3, 5) * v_max) / 3 < F(7, 5) and 25 * (1 + j_max) / 8 < F(16, 5)

    D_min = 1 - F(7, 5) * d_max - F(16, 5) * v_max**2
    assert D_min == F(102, 125)  # 0.816
    assert 4 * h_max / (1 - F(7, 5) * d_max) < F(221, 100) ** 2
    assert F(16, 5) ** 2 * h_max / D_min**3 < F(23, 5) ** 2
    assert 5 / (2 * D_min) < F(307, 100) and 25**2 / (64 * D_min**3) < F(17, 4) ** 2
    assert F(307, 100) + (F(23, 5) + F(17, 4)) * v_max < F(22, 5)

    a_c, b_c = F(221, 100), F(22, 5)
    assert 5 * v_max * (a_c + b_c * v_max) < F(11, 5)

    # Deficit bound when lambda < gamma:
    # Step 2 gives 8/u - 1 + (2 + u - 47/u)*r < 0; for u = 6 + s (s > 0),
    # u*(2 + u - 47/u) = s^2 + 14*s + 1 > 0, forcing 8/u < 1 (u > 8), v < 3/25, t < 14*v.
    _, s_pos = sympy_field("s_pos", QQ)
    u_shift = 6 + s_pos
    assert u_shift * (2 + u_shift - 47 / u_shift) == s_pos**2 + 14 * s_pos + 1
    assert 2 + 6 - F(47, 6) > 0 and 2 + 8 - F(47, 8) > F(2, 5) * (1 + 8)
    assert j_max + F(1, 9) < F(3, 25) and 5 * (a_c + b_c * F(3, 25)) < 14
    L_c = F(101, 100)
    assert 1 + j_max < L_c
    slack = [
        5 - L_c * a_c * a_c,
        L_c * (8 * a_c * a_c - 2 * a_c * b_c) - F(7, 5) * 14,
        L_c * (16 * a_c * b_c - b_c * b_c) - F(3, 5) * 14**2,
        L_c * 8 * b_c * b_c,
    ]
    assert min(slack) > 0

    emit_domain(
        "curv:bump_additional_stationary",
        kind="identities_and_rational_bounds",
        domain="Lower pair with earlier stationary point and W_e'(h_e) > 2/9",
        d_max=str(d_max),
        j_over_d_max="1/29",
        v_max=str(v_max),
        deficit_slack=[str(val) for val in slack],
    )


def run() -> None:
    for sig in (1, -1):
        verify_field_core(sig)
    verify_exterior_constants()
    for sig in (1, -1):
        verify_exterior_profiles(sig)
    verify_pole_chain()
    for high in (False, True):
        verify_lower_discriminant(high)
    verify_upper_identities()
    for high in (False, True):
        verify_upper_discriminant(high)
    verify_upper_late()
    verify_interior_speed()
    verify_additional_stationary()
    print("cert_14_curvature.py: all Section 14 exact certificates passed.")


if __name__ == "__main__":
    run()
