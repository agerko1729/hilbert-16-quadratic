"""Exact algebraic and rational-interval certificate for Section 15 (Jacobi coordinates).

Checks identities, polynomial signs and rational bounds on exponentials
and square roots used in the Jacobi comparison. The analysis of the orbit
and the derivation of the integral formula are given in the manuscript.

Zero floating-point arithmetic. Fails fast under python -O.
"""
from __future__ import annotations

import pathlib
import sys

if not __debug__:
    raise RuntimeError("Certificates require Python assertions enabled (do not pass -O).")

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from _kernel import (
    Fraction as F,
    assert_eq_zero,
    assert_positive_orthant_sympy,
    assert_same,
    emit_domain,
    require_assertions,
    sp,
)


def lam(J, J1, J2):
    """Projective curvature operator Lambda[J] = 1/4 + (1/2) J J'' - (1/4) (J')^2."""
    return (1 + 2 * J * J2 - J1**2) / 4


def exp_interval(x, n: int) -> tuple[F, F]:
    """Rigorous rational enclosure [lo, hi] for exp(x) with 0 < x < n + 2.

    Uses the exact Taylor partial sum of degree n and bounds the positive
    remainder by its first omitted term times the geometric series majorant
    1 / (1 - x / (n + 2)).
    """
    x = F(x)
    assert 0 < x < n + 2
    term = total = F(1)
    for k in range(1, n + 1):
        term *= x / k
        total += term
    return total, total + term * x / (n + 1) / (1 - x / (n + 2))


def verify_coordinates_and_taylor() -> None:
    """Verify Jacobi coordinate, slope, Green, and Taylor-remainder identities
    for Lemmas jac:coordinates and jac:integral.
    """
    Y, V, Ys, Vs, l_sym, W2, ex = sp.symbols("Y V Ys Vs l W2 ex")
    v = Y - 2 * V
    # ex = exp(s), l_sym = W'(omega), W2 = W''(omega); columns solve y'' + y' + l y = 0.
    flow = {ex: ex, Y: Ys, V: Vs, Ys: -Ys - l_sym * Y, Vs: -Vs - l_sym * V, l_sym: W2 * v}

    def ds(expr):
        return sp.cancel(sum(sp.diff(expr, k) * val for k, val in flow.items()))

    r = V / Y
    J = ds(r)

    def dr(expr):
        return sp.cancel(ds(expr) / J)

    rho = ex * (Y * Vs - Ys * V)
    assert_same(ds(rho), 0)
    assert_same(J, rho / (ex * Y**2))
    assert_same(v, (1 - 2 * r) * Y)
    J1, J2 = dr(J), dr(dr(J))
    assert_same(J1, -1 - 2 * Ys / Y)
    assert_same(lam(J, J1, J2), l_sym)
    assert_same(dr(J2), (1 - 2 * r) * 2 * W2 * Y / J**2)

    # Smooth change of launch coordinate at a truncated cut.
    E = sp.Symbol("E")
    t_fn, y_fn = sp.Function("t")(E), sp.Function("y")(E)
    dt = t_fn.diff(E) / y_fn.diff(E)
    assert_same(
        dt.diff(E) / y_fn.diff(E),
        t_fn.diff(E, 2) / y_fn.diff(E) ** 2
        - t_fn.diff(E) * y_fn.diff(E, 2) / y_fn.diff(E) ** 3,
    )

    # Speed equations in height from omega_ss + omega_s + W(omega) = 0:
    # outgoing leg omega_s = p(omega) > 0 => p*p_omega = -p - W;
    # returning leg omega_s = -n(omega) < 0 => n*n_omega = n - W.
    s_sym = sp.Symbol("s")
    om = sp.Function("omega")(s_sym)
    p_h, n_h, W_h = sp.Function("p"), sp.Function("n"), sp.Function("W")
    out_ode = (sp.diff(p_h(om), s_sym) + p_h(om) + W_h(om)).subs(om.diff(s_sym), p_h(om))
    ret_ode = (sp.diff(-n_h(om), s_sym) + (-n_h(om)) + W_h(om)).subs(om.diff(s_sym), -n_h(om))
    assert_same(out_ode - (p_h(om) * sp.diff(p_h(om), om) + p_h(om) + W_h(om)), 0)
    assert_same(ret_ode - (n_h(om) * sp.diff(n_h(om), om) - n_h(om) + W_h(om)), 0)

    # Third derivative of M(E), using M'(E) = exp(-t_0(E)), at a match through order two.
    T, TE, Tee, Tii = sp.symbols("T TE Tee Tii")
    third = sp.diff(sp.exp(-t_fn), E, 2)

    def ret_third(second):
        return third.xreplace({t_fn: T, t_fn.diff(E): TE, t_fn.diff(E, 2): second})

    assert_same((ret_third(Tee) - ret_third(Tii)) * sp.exp(T), Tii - Tee)

    # Moving-endpoint, Green, and Taylor-subtraction identities (Lemma jac:integral).
    duration = sp.Symbol("duration")
    omega = sp.Function("omega")(s_sym, duration)
    V_col = omega.diff(duration)
    U_col = omega.diff(s_sym) + V_col

    def diagonal_derivative(expr):
        return expr.diff(s_sym) + expr.diff(duration)

    d_speed = diagonal_derivative(omega.diff(s_sym))
    d2_height = diagonal_derivative(diagonal_derivative(omega))
    assert_same(U_col.diff(s_sym), d_speed)
    assert_same(V_col.diff(duration), d2_height - d_speed - V_col.diff(s_sym))
    # On the diagonal the height is constant and the speed is -n(duration).
    p, n, A, rho_s, ex_s, J1p = sp.symbols("p n A rho ex J1p")
    J0, J1_end = rho_s / p**2, rho_s / (ex_s * n**2)
    pt, nt = rho_s / p, rho_s / (ex_s * n)
    pptt = rho_s * (F(1, 2) - A) - pt**2
    Vs_end = n * (J1_end - (1 + J1p) / 2)
    Us_end, omega_tt = -nt, nt - Vs_end
    assert_same((pptt + ex_s * Us_end * omega_tt) / rho_s, -A - J0 - J1p / 2)

    s_sym = sp.Symbol("s")
    a_fn, b_fn = sp.Function("a")(s_sym), sp.Function("b")(s_sym)
    jac_op = lambda fn: fn.diff(s_sym, 2) + fn.diff(s_sym) + l_sym * fn
    assert_same(
        sp.diff(sp.exp(s_sym) * (a_fn * b_fn.diff(s_sym) - a_fn.diff(s_sym) * b_fn), s_sym),
        sp.exp(s_sym) * (a_fn * jac_op(b_fn) - b_fn * jac_op(a_fn)),
    )

    r_s, Y_s, J_s, Z_s = sp.symbols("r Y J Z")
    W2_sub = Z_s * J_s**2 / (2 * Y_s)
    assert_same(((1 - r_s) * Y_s) * W2_sub * (r_s * Y_s) ** 2 / (J_s**2 * Y_s**2), r_s**2 * (1 - r_s) * Z_s / 2)
    for m_w, weight in [(r_s, r_s**2), (1 - r_s, r_s**2 - 1)]:
        assert_same(weight * (1 - 2 * r_s) - 2 * r_s**2 * (1 - r_s), -(m_w**2))
        varpi = m_w**2 / (1 - 2 * r_s)
        assert_same(sp.diff(varpi, r_s, 3), 12 / (1 - 2 * r_s) ** 4)

    d0, d1, beta = sp.symbols("d0 d1 beta")
    P_tay = d0 + d1 * (r_s - F(1, 2)) + beta * (r_s - F(1, 2)) ** 2 / 2
    ends = P_tay.subs(r_s, 0) + P_tay.subs(r_s, 1)
    assert_same(beta + 2 * ends, 3 * beta / 2 + 4 * d0)
    assert_same(6 * ends - 8 * d0, 3 * beta / 2 + 4 * d0)

    # Independent kernel verification for the Taylor-remainder integral.
    u_pos, v_pos = sp.symbols("u v", positive=True)
    c_half = sp.Rational(1, 2)
    kernel = v_pos * sp.integrate((u_pos - v_pos) ** 2 / u_pos**4, (u_pos, v_pos, c_half))
    assert_same(kernel, (1 - 2 * v_pos) ** 3 / 3)
    assert_same(2 * v_pos * (c_half - v_pos) ** 2 + F(3, 4) * kernel, (c_half - v_pos) ** 2)

    emit_domain(
        "jac_coordinates_and_taylor",
        kind="identities",
        domain="Y, J, t_{0,E} > 0; 0 < r < 1 off r = 1/2; 0 < v < u < 1/2",
    )


def verify_clocks_and_columns() -> None:
    """Verify moving-cut clock, logarithmic-derivative, and turn-Taylor
    identities for Lemmas jac:clocks, jac:positive, and jac:columns.
    """
    p, n, W, ex, ep, WH, zi, ze, r = sp.symbols("p n W ex ep WH zi ze r")
    L = p + n
    z = (p - n) / L
    tp, tn = n / L, p / L
    pt, nt = (p + W) * tp, (W - n) * tn
    assert_same(pt + nt, W)
    assert_same((2 * p * pt - 2 * n * nt) / (p**2 - n**2), (1 - z**2) / (2 * z))
    w = n / (p - n)
    assert_same(tp - (1 - z**2) / (2 * z), -w)
    assert_same((1 - ze) / (2 * ze) - (1 - zi) / (2 * zi), (zi - ze) / (2 * zi * ze))

    fc = WH**2 * ep / (p**2 - n**2)
    Spsq = p * p / (ep * WH**2)
    Snsq = n * n * ex / (ep * WH**2)
    assert_same(tp / Spsq, fc * w / (1 + w) ** 2)
    assert_same(tn / Snsq, fc * (1 + w) / (ex * w**2))
    assert_same(fc * (1 - n / p) ** 2, z / Spsq)
    assert_same((tp / Spsq) / (tn / Snsq), ex * (n / p) ** 3)
    assert_same(sp.diff(r / (1 - 2 * r), r), 1 / (1 - 2 * r) ** 2)
    assert_same(sp.diff((1 - r) / (2 * r - 1), r), -1 / (1 - 2 * r) ** 2)
    assert_same(n**2 / (L * L * z), (1 - z) ** 2 / (4 * z))

    T = sp.Symbol("T")
    for sign in (1, -1):
        tau = T / 2 - sign * T**2 / 24
        assert_same(sp.cancel(1 / tau - 2 / T).subs(T, 0), F(sign, 6))

    # Turn-value and endpoint identities (jac:turn, jac:incoming).
    a, h, d, eps, k, d1, c = sp.symbols("a h delta eps k d1 c")
    M, N = a + h, a - h
    Mi, Ni = (1 + k) * M, N - d1
    ai, hi = (Mi + Ni) / 2, (Mi - Ni) / 2
    Us, Vs = (-h - F(1, 2)) * c, (a - F(1, 2)) * c
    assert_same((Vs - Us) / (4 * c), M / 4)
    assert_same(-1 - (Us + Vs) / c, -N)
    d0 = (Mi - M) / 4
    J2e = (2 * N * N - 8 * d) / M
    J2i = (2 * Ni * Ni + 8 * eps) / Mi
    assert_same(lam(M / 4, -N, J2e), F(1, 4) - d)
    assert_same(lam(Mi / 4, -Ni, J2i), F(1, 4) + eps)
    beta = J2i - J2e
    P0, P1 = d0 - d1 / 2 + beta / 8, d0 + d1 / 2 + beta / 8
    assert_same(P0, (ai**2 + eps) / Mi - (a * a - d) / M)
    assert_same(P1, (hi**2 + eps) / Mi - (h * h - d) / M)
    assert_same((1 + k) * N - Ni, 2 * (hi - (1 + k) * h))
    assert_same((1 + k) * N - Ni, -2 * (ai - (1 + k) * a))

    emit_domain(
        "jac_clocks_and_columns",
        kind="identities",
        domain="p > n > 0; W(H) > 0; M > 0, M_i = (1 + k) M > 0; open halves 0 < r < 1/2 and 1/2 < r < 1",
    )


def verify_curvature_and_envelope() -> None:
    """Verify curvature-operator, replacement, B-equation, outgoing-time, and
    projective-envelope identities for Lemmas jac:curvature and jac:envelope.
    """
    t, r, J, Jp, Y, v, W, l_sym, Phi, Phi1, Phi2 = sp.symbols(
        "t r J Jp Y v W l Phi Phi1 Phi2"
    )
    Ylog = -(1 + Jp) / 2
    assert_same(2 * Ylog * J + Jp * J + J, 0)
    a_exp = -F(2, 5)
    product = (a_exp * a_exp + a_exp + l_sym) * Phi + ((2 * a_exp + 1) * v - v - W) * Phi1 + v * v * Phi2
    assert_same(product / Phi, l_sym - F(6, 25) - (W + F(4, 5) * v) * Phi1 / Phi + v * v * Phi2 / Phi)

    J1 = 1 + 2 * W / v - 4 * J / (1 - 2 * r)
    assert_same(-2 * J * v / (1 - 2 * r) - v * (1 + J1) / 2, -v - W)
    Qlog = (F(1, 10) + J1 / 2 + v * Phi1 / Phi) / J
    assert_same(Qlog + 2 / (1 - 2 * r), (F(3, 5) + W / v + v * Phi1 / Phi) / J)

    xi, xi1, x = sp.symbols("xi xi1 x")
    changed = product.subs(
        {Phi: 1, Phi1: -xi / W, Phi2: (xi**2 + l_sym * xi - W * xi1) / W**2, v: x * W / xi}
    )
    assert_same(changed, l_sym - F(6, 25) + xi + F(4, 5) * x + (1 + l_sym / xi - W * xi1 / xi**2) * x**2)
    assert_same((l_sym - F(6, 25) + xi) * (l_sym + xi) - F(4, 25) * xi, (l_sym + xi) ** 2 - F(2, 5) * (l_sym + xi) + F(4, 25) * l_sym)
    assert_same(F(1, 4) + F(4, 5) * x * x - F(1, 5) - F(2, 5) * x, F(4, 5) * (x - F(1, 4)) ** 2)

    # B = sqrt(J_i / J_e) equation (jac:B) without square roots.
    K, B = sp.Function("K")(r), sp.Function("B")(r)
    delta_op = lambda fn: F(1, 4) - lam(fn, fn.diff(r), fn.diff(r, 2))
    assert_same(K * sp.diff(K * B.diff(r), r), delta_op(K) * B - delta_op(K * B**2) / B**3)
    assert_same(K / (K * B**2) - 1, 1 / B**2 - 1)

    # Energy square, outgoing kernel, chord integral, and descent loss (Lemma jac:curvature Step 4).
    X = sp.Symbol("X")
    gap = X**2 + X**-2 - X - X**-1 - 3 * (X - X**-1) ** 2 / 4
    assert_same(gap, (X + X**-1 - 2) ** 2 / 4)
    assert_eq_zero(sp.expand(4 * X**2 * (X**2 - X) - (X**4 - 1) - (X - 1) ** 2 * (3 * X**2 + 2 * X + 1)))
    ker = 4 + (2 * t - 4) * sp.exp(t / 2)
    assert_same(ker.diff(t, 2) - ker.diff(t) + ker / 4, 1)
    assert_same(ker.subs(t, 0), 0)
    assert_same(ker.diff(t).subs(t, 0), 0)
    assert_same(ker.subs(t, F(5, 2)), 4 + sp.exp(sp.Rational(5, 4)))
    assert_same(sp.integrate(t ** (-sp.Rational(3, 2)), (t, F(1, 9), 1)), 4)
    exp54_lo, _ = exp_interval(F(5, 4), 6)
    assert F(2, 9) - F(4, 75) > 1 / (4 + exp54_lo)

    # Projective change of coordinate y = (r - c) / L (Lemma jac:envelope).
    b = sp.Symbol("b")
    L_lin = 1 + b * (r - F(1, 2))
    assert_same(sp.diff((r - F(1, 2)) / L_lin, r), 1 / L_lin**2)
    dy = lambda fn: sp.cancel(fn.diff(r) * L_lin**2)
    q_fn = K / L_lin**2
    q1, q2 = dy(q_fn), dy(dy(q_fn))
    assert_same(q1, K.diff(r) - 2 * b * K / L_lin)
    assert_same(q2, L_lin * L_lin * K.diff(r, 2) - 2 * L_lin * b * K.diff(r) + 2 * b * b * K)
    assert_same(lam(q_fn, q1, q2), lam(K, K.diff(r), K.diff(r, 2)))
    assert_same(dy(q2), L_lin**4 * K.diff(r, 3))

    emit_domain(
        "jac_curvature_and_envelope",
        kind="identities_and_scalar_bound",
        domain="regular legs; B, J, L > 0; xi, W > 0 on replaced segment; X = sqrt(B_0) > 1",
        exp_5_4_lower=str(exp54_lo),
    )


def verify_affine_and_exterior() -> None:
    """Verify constant-slope column formulas, cut speed ODEs, trial integral,
    and outgoing duration estimates for Lemma jac:affinebounds.
    """
    E, C, S, d = sp.symbols("E C S d")
    a = ((E - C) / 2 - d * S) / (E - C - S / 2)
    h = ((C - 1 / E) / 2 - d * S) / (1 / E - C + S / 2)
    assert_same(E * (a - F(1, 2)), C * a - d * S + (S * a - C) / 2)
    assert_same((h + F(1, 2)) / E, C * h - d * S - (S * h - C) / 2)
    for b_sgn in (F(1, 2), -F(1, 2)):
        D_den = E - C - b_sgn * S
        assert_same(b_sgn * E - d * S - b_sgn * C - b_sgn * D_den, (F(1, 4) - d) * S)
        assert_same(D_den.subs({E: 1, C: 1, S: 0}), 0)

    p, n, P_val, W = sp.symbols("p n P W")
    aa, hh = P_val / p**2, P_val / (E * n) ** 2
    Fc = 1 / (1 / aa - E**-2 / hh)
    assert_same(Fc, P_val / (p**2 - n**2))
    assert_same(1 - aa / Fc, n**2 / p**2)

    def cut_data(subs_map):
        u_col, v_col = [sp.cancel(col.subs(subs_map, simultaneous=True)) for col in (a, h)]
        D_sub = subs_map[d]
        force = sp.cancel(1 / (1 / (u_col * u_col - D_sub) - 1 / (subs_map[E] ** 2 * (v_col * v_col - D_sub))))
        return u_col, v_col, force

    y, x = sp.symbols("y x")
    # Slope 2/9 (delta = 1/36), y = exp(t/6), x = t/2.
    u_b, v_b, Fb = cut_data({E: y**3, d: F(1, 36), C: (y + 1 / y) / 2, S: 3 * (y - 1 / y)})
    assert_same(Fb, F(2, 9) / (1 - y**-2) ** 3)
    assert_same(1 - (u_b * u_b - F(1, 36)) / Fb, y**-4)

    # Slope 1/4 (delta = 0).
    a0, h0, F0 = cut_data({E: y**3, d: 0, C: 1, S: 2 * x})
    sh, ch = (y**3 - y**-3) / 2, (y**3 + y**-3) / 2
    assert_same(a0 - h0 - F(1, 3), (x * sh - 4 * (ch - 1) + x * x) / (3 * (2 * x * sh - 2 * (ch - 1) - x * x)))
    assert_same(F0 / Fb, 9 * ((y - 1 / y) / 2) ** 3 / (2 * (sh - x)))

    # Cut speed equations (jac:m) and turn expansion.
    z, m, l_sym = sp.symbols("z m l")
    cut_dot = {p: (p + W) * n / (p + n), n: (W - n) * p / (p + n), W: -l_sym * p * n / (p + n)}

    def dot(expr):
        return sp.cancel(sum(sp.diff(expr, k) * val for k, val in cut_dot.items()))

    zv = (p - n) / (p + n)
    mv = sp.cancel(dot(p) / p - dot(n) / n)
    assert_same(mv, 1 - 4 * zv * W / ((p + n) * (1 - zv**2)))
    assert_same(dot(zv), (1 - zv**2) * mv / 2)
    rhs = (4 * l_sym - 1 + m**2) * z**2 + (1 - m) * (1 - 3 * m)
    assert_same(4 * zv * dot(mv), rhs.subs({z: zv, m: mv}))
    assert_same(rhs.subs({l_sym: F(1, 4), m: F(1, 2)}), (z**2 - 1) / 4)
    coef = 3 * (1 - m) / (4 * z) - z * (m + F(1, 3)) / 4
    assert_same(rhs / (4 * z) + coef * (m - F(1, 3)), z * (l_sym - F(2, 9)))

    t_s, b_s = sp.symbols("t b")
    turn_m = F(1, 3) + b_s * t_s**2
    residual = rhs.subs({m: turn_m, z: t_s / 6}) - 4 * t_s / 6 * turn_m.diff(t_s)
    assert_same(sp.expand(residual).coeff(t_s, 2), F(1, 9) * (l_sym - F(2, 9) - 30 * b_s))

    # Trial integral int_0^1 (1 - x)^2 (1 - x^2)^{-3/2} dx = 2 - pi/2 < 1/2.
    xtrial = (1 - y**2) / (1 + y**2)
    root = 2 * y / (1 + y**2)
    assert_same(1 - xtrial**2, root**2)
    assert_same(-((1 - xtrial) ** 2) * xtrial.diff(y) / root**3, 2 * y**2 / (1 + y**2))
    assert_same(sp.integrate(2 * y**2 / (1 + y**2), (y, 0, 1)), 2 - sp.pi / 2)
    assert_same(1 / (1 + y**2) - sum((-y * y) ** j for j in range(8)), y**16 / (1 + y * y))
    assert sum(F((-1) ** j, 2 * j + 1) for j in range(8)) > F(3, 4)

    # Outgoing affine duration tau(t) = 1/a_{[0]}(t) = 2 - t / (exp(t/2) - 1).
    tau = 2 - 2 * x / (sp.exp(x) - 1)
    assert_same(1 / a0, 2 - 2 * x / (y**3 - 1))
    ht = (x - 1) * sp.exp(x) + 1
    assert_same(tau.diff(x), 2 * ht / (sp.exp(x) - 1) ** 2)
    assert_same(ht.subs(x, 0), 0)
    assert_same(ht.diff(x), x * sp.exp(x))
    assert_same((F(1, 2) + 1 / x) * tau - 1, 2 * (sp.exp(x) - 1 - x - x**2 / 2) / (x * (sp.exp(x) - 1)))

    exp4_lo, _ = exp_interval(4, 12)
    assert exp4_lo > 45 and 2 - 8 / (exp4_lo - 1) > 2 - F(8, 44) == F(20, 11)

    emit_domain(
        "jac_affine_and_exterior",
        kind="identities_and_duration_bounds",
        domain="t > 0, 0 <= delta < 1/4 for affine formulas; p > n > 0 for cut equations",
        exp4_lower=str(exp4_lo),
        tau8_lower="20/11",
        trial_constant_upper="1/2",
    )


def verify_switch_and_excess() -> None:
    """Verify returning-derivative tests, outgoing secant decomposition (including
    the early-switch identity), and affine-excess formulas for
    Lemmas jac:late, jac:earlymax, and jac:earlyexcess.
    """
    w, u, b, x, m, h = sp.symbols("w u b x m h")
    eta = (1 + w) / w**2
    theta = w / (1 + w) ** 2
    assert_same(eta.diff(w, 2), 2 * (w + 3) / w**4)

    bound = eta - (1 + w) * eta.diff(w) - w * (1 + w) * m * eta.diff(w, 2)
    assert_same(bound, 2 * (1 + w) / w**3 * (1 + w - (3 + w) * m))
    assert_same(bound.subs(m, F(1, 3)), 4 * (1 + w) / (3 * w * w))
    assert_same(((1 + w) / (3 + w)).subs(w, u / (1 - u)), 1 / (3 - 2 * u))
    assert 1 / (3 - 2 * F(1, 8)) == F(4, 11) > F(9, 25)

    # Secant test in Lemma jac:earlymax (full secant switch decomposition identity).
    chi = theta.diff(w).subs(w, u / (1 - u))
    assert_same(chi, (1 - u) ** 2 * (1 - 2 * u))
    assert_same(chi.diff(u), -2 * (1 - u) * (2 - 3 * u))
    assert_same(chi.subs(u, F(2, 3)), -F(1, 27))
    assert_same((theta - chi * w).subs(w, u / (1 - u)) + chi.diff(u) * x, 2 * (1 - u) * (u * u + (3 * u - 2) * x))

    wi, we, fi, fe, chi0, chi0p = sp.symbols("wi we fi fe chi0 chi0p")
    th = lambda arg: arg / (1 + arg) ** 2
    remainder = th(we) - th(wi) - chi0 * (we - wi)
    a_dot = -fi * th(wi) + fe * th(we)
    g_dot = -wi * fi + we * fe
    for w_active, f_other in ((wi, fe), (we, fi)):
        assert_same(
            a_dot - chi0p * (fi - fe) - chi0 * g_dot,
            -(fi - fe) * (th(w_active) - chi0 * w_active + chi0p) + f_other * remainder,
        )

    z = sp.Symbol("z")
    assert_same(2 * (1 - z * z) / (4 * (1 + z)), (1 - z) / 2)
    assert_same(sp.diff(2 * sp.log(1 + z) - z, z), (1 - z) / (1 + z))

    # Affine excess identities (Lemma jac:earlyexcess).
    psi = theta - h * eta
    psi_w = psi.diff(w)
    assert_same(psi_w.diff(w), 2 * (w - 2) / (1 + w) ** 4 - 2 * h * (w + 3) / w**4)
    hb = w**3 / (1 + w) ** 3
    assert_same(psi_w.subs(h, hb), 3 / (1 + w) ** 3)
    assert_same(psi_w.diff(w).subs(h, hb), -6 * (1 + 2 * w) / (w * (1 + w) ** 4))

    fb = F(2, 9) * (1 + b) ** 3
    data_b = {w: b, h: hb.subs(w, b)}
    assert_same(psi.subs(data_b, simultaneous=True), 0)
    assert_same(fb * psi_w.subs(data_b, simultaneous=True), F(2, 3))

    # Limit of E_{[delta]}(infinity) with x = sqrt(delta).
    limit = F(1, 2) - x - F(1, 3) - F(2, 3) * ((F(1, 4) - x * x) / F(2, 9) - 1)
    assert_same(limit, 3 * (F(1, 6) - x) ** 2)
    assert_same(limit - limit.subs(x, sp.sqrt(2) * x), (sp.sqrt(2) - 1) * x - 3 * x * x)

    emit_domain(
        "jac_switch_and_excess",
        kind="identities",
        domain="w, wi, we, b > 0; 0 < u, z < 1; x = sqrt(delta) in (0, 1/6)",
    )


def verify_short_early_and_central() -> None:
    """Verify short-duration, long-duration endpoint, cubic-deficit, and central-
    coefficient bounds for Lemmas jac:short, jac:earlyendpoint, and jac:coefficient.
    """
    X = sp.Symbol("X")

    # Lemma jac:short: series coefficient ratio for j >= 3 (equality at j = 3).
    j = X + 3
    coeff_gap = sp.Poly(3 * (2 * j) * (2 * j - 1) * (4 * j - 6) - 270 * (2 * j - 4), X)
    assert coeff_gap.nth(0) == 0 and all(v >= 0 for v in coeff_gap.all_coeffs())

    L, H = exp_interval(F(4, 3), 12)
    assert F(37936, 10000) < L < H < F(37937, 10000)
    sinh_r = lambda y: (y - 1 / y) / 2
    cosh_r = lambda y: (y + 1 / y) / 2
    sl, sh = sinh_r(L**3), sinh_r(H**3)
    cl, ch = cosh_r(L**3), cosh_r(H**3)
    den = 3 * (8 * sl - 2 * (ch - 1) - 16)
    assert sl > 4 and den > 0 and 4 * sh - 4 * (cl - 1) + 16 > 0
    Nhi = (4 * sh - 4 * (cl - 1) + 16) / den
    RFlo = 9 * sinh_r(L) ** 3 / (2 * (sh - 4))
    excess_8_hi = Nhi - F(2, 3) * (RFlo - 1)
    assert excess_8_hi < F(1, 250)
    r_margin = F(5961, 1000000) - (F(1, 2) + F(1, 36)) / 250
    assert r_margin > 0 and r_margin * r_margin > F(4, 250 * 1080)
    assert F(5961, 1000000) < F(1, 128)

    # Lemma jac:earlyendpoint: endpoint identity, quadratic discriminants, cubic bound, scalar margins.
    a, h, d, eps, k, d1 = sp.symbols("a h delta eps k d1")
    M, N = a + h, a - h
    Mi, Ni = (1 + k) * M, N - d1
    ai = (Mi + Ni) / 2
    d0 = (Mi - M) / 4
    beta = (2 * Ni * Ni + 8 * eps) / Mi - (2 * N * N - 8 * d) / M
    P0 = d0 - d1 / 2 + beta / 8
    assert_same(Mi * P0, d + eps - a * d1 + k * (a * h + d) + (ai - a) ** 2)

    q = F(9, 1000)
    for root, target in [(F(47, 500), F(1)), (F(94868, 10**6), F(9606, 10**4))]:
        assert 0 < root < F(1, 6) and root * root < q
        assert (F(11, 20) / q + 1) * 3 * (F(1, 6) - root) ** 2 < target

    for root, target in [(F(141, 100), F(1)), (F(141421, 10**5), F(9427, 10**4))]:
        assert 0 < root and root * root < 2
        assert (F(11, 20) + q) * (13 - 8 * root) < target

    for sign in (-1, 1):
        h_quad = F(1, 4) + F(27, 175) * X * (2 * X / 7 + sign) - q * (2 * X + 5 * sign) ** 2
        h_poly = sp.Poly(49000 * h_quad, X)
        assert h_poly.all_coeffs() == [396, -1260 * sign, 1225]
        assert h_poly.discriminant() < 0

    # Cubic bound: u^2 (1 - u) <= 4/27 on u >= 0, and u^2 (1 - u) > 2/27 on (1/3, 2/3).
    u_pos = sp.Symbol("u_pos", positive=True)
    assert_same(F(4, 27) - u_pos**2 * (1 - u_pos), (3 * u_pos - 2) ** 2 * (3 * u_pos + 1) / 27)
    u_mid = F(1, 3) + F(1, 3) * u_pos / (1 + u_pos)
    assert_positive_orthant_sympy(u_mid**2 * (1 - u_mid) - F(2, 27), u_pos)

    # Lemma jac:coefficient: central identity, factorization, square completion, and 5/432 margin.
    val = Mi * (F(3, 2) * beta + 4 * d0) / 3
    assert_same(val, 4 * (d + eps) - 2 * N * d1 + d1**2 - k * (N**2 - M**2 / 3 - 4 * d) + k * k * M * M / 3)
    kappa_sym = sp.Symbol("kappa")
    assert_same(N**2 - (N + 2 * kappa_sym) ** 2 / 3 - 4 * kappa_sym**2, F(2, 3) * (N - 4 * kappa_sym) * (N + 2 * kappa_sym))
    assert_same(k * k * M * M / 3 - k * M / 18, (k * M - F(1, 12)) ** 2 / 3 - F(1, 432))

    assert F(1, 12) ** 2 < F(1, 128) < F(1, 6) ** 2
    assert 3 * (F(1, 6) - F(1, 12)) ** 2 == F(1, 48)
    assert 2 * F(5, 12) * F(1, 48) == F(5, 288)
    assert F(3, 4) * F(1, 18) ** 2 == F(1, 432)
    assert F(4, 128) - F(5, 288) - F(1, 432) == F(5, 432) > 0

    emit_domain(
        "jac_short_early_and_central",
        kind="identities_orthant_and_scalar_bounds",
        domain="0 < t_0 <= 8 (short); delta in [1/128, 1/36) split at 9/1000 (long); k > 0, M > 0",
        exp_4_3_bracket=[str(L), str(H)],
        excess_at_8_upper=str(excess_8_hi),
        central_square_margin="5/432",
    )


def verify_additional_stationary() -> None:
    """Verify slope-6/25 comparison, reparametrized input cost, exact lower bound
    1/10 + (405 + d_h) / (25 (5 + 2 d_h)^2), and all four duration regimes for
    Lemmas jac:monotone and jac:bumpgap.
    """
    # Lemma jac:monotone: affine data at slope 6/25 (delta = 1/100), y = exp(-t/10), v = exp(-t/5).
    y, v = sp.symbols("y v")
    E, C, S = y**-5, (1 / y + y) / 2, 5 * (1 / y - y)
    a_c = sp.cancel(((E - C) / 2 - S / 100) / (E - C - S / 2))
    h_c = sp.cancel(((C - 1 / E) / 2 - S / 100) / (1 / E - C + S / 2))
    u_c = v**2 * (2 + v) / (1 + 2 * v)
    m_c = sp.Rational(2, 5) - 3 * v / (5 * (2 + v) * (1 + 2 * v))
    assert_same(y**10 * (a_c * a_c - F(1, 100)) / (h_c * h_c - F(1, 100)), u_c.subs(v, y * y) ** 2)
    assert_same(v * sp.diff(u_c, v) / (5 * u_c), m_c)
    assert_same(sp.diff(m_c, v), 6 * (v**2 - 1) / (5 * (2 + v) ** 2 * (1 + 2 * v) ** 2))
    assert m_c.subs(v, 1) == F(1, 3)

    exp_3_5_hi = exp_interval(F(3, 5), 8)[1]
    exp_6_5_hi = exp_interval(F(6, 5), 9)[1]
    assert exp_3_5_hi < 2 and exp_6_5_hi < F(10, 3)
    assert m_c.subs(v, F(1, 2)) == F(17, 50)
    assert m_c.subs(v, F(3, 10)) < F(9, 25) < F(4, 11)
    assert u_c.subs(v, F(3, 10)) > F(1, 8)

    # Lemma jac:bumpgap: reparametrized slope-input identity (jac:cost).
    a, b, l_sym, m, z = sp.symbols("a b l m z")

    def mdot(m_val, l_val):
        return ((4 * l_val - 1 + m_val * m_val) * z * z + (1 - m_val) * (1 - 3 * m_val)) / (4 * z)

    I_cost = l_sym + (1 - a * a) * (F(1, 4) - l_sym) + b * m / z - (1 - a) * (1 + a - 4 * a * m) / (4 * z * z)
    assert_same(mdot(a * m, I_cost), b * m + a * a * mdot(m, l_sym))

    d_max, T_split = F(2, 25), F(11, 5)
    lmin = F(6, 25) - d_max / 10
    assert lmin > F(2, 9) and 2 * (F(1, 4) - lmin) < F(1, 25)
    assert 6 / (1 - d_max) < F(33, 5)

    # Exact coefficient estimate for t >= 11/5 (plus coarse bound check).
    x = sp.Symbol("x")
    P_h = 5 + 2 * x
    gamma = F(1, 4) - 1 / (4 * P_h**2)
    ld = F(6, 25) - x / 10
    exact_expr = (gamma - ld) / x + 16 / P_h**2
    assert_same(exact_expr, F(1, 10) + (405 + x) / (25 * P_h**2))
    assert_same(sp.diff(exact_expr, x), -(1615 + 2 * x) / (25 * P_h**3))
    exact_val = exact_expr.subs(x, d_max)
    coarse_val = F(1, 10) + 16 / (5 + 2 * d_max) ** 2
    assert exact_val == F(117911, 166410) > coarse_val == F(116641, 166410) > F(7, 10)
    assert exact_val - F(7, 10) == F(712, 83205) and coarse_val - F(7, 10) == F(77, 83205)

    # C^1 time-warping profile T_d(t) and initial cooperative limit.
    t = sp.Symbol("t")
    slow = t - x * t * (1 - t / 6)
    fast = 6 + (1 + x) * (t - 6)
    assert_same(slow.subs(t, 6), fast.subs(t, 6))
    assert_same(slow.diff(t).subs(t, 6), fast.diff(t))
    assert_same(1 - slow.diff(t), x * (1 - t / 3))
    assert_same(slow.diff(t, 2), x / 3)
    assert_same(fast - t, x * (t - 6))
    assert_same(-(1 - (1 - x) / 3) / (4 * (1 - x) / 6), -(2 + x) / (2 * (1 - x)))

    # Regime 1: 0 < t <= 11/5.
    assert 9 * (2 - 4 * F(17, 50)) == F(144, 25)
    assert F(144, 25) / 3 + F(1, 25) * T_split + F(17, 50) * (F(33, 5) + T_split * T_split / 18) / 3 < F(14, 5)
    assert F(14, 5) - T_split / 5 > 0
    assert -F(144, 25) + F(14, 5) * T_split - T_split * T_split / 10 < 0
    assert_eq_zero(
        sp.expand(
            -F(144, 25)
            + F(14, 5) * t
            - t * t / 10
            + 5
            - F(7, 5) * t
            - F(3, 5) * t * t
            + F(3, 50)
            + F(7, 10) * (t - 1) ** 2
        )
    )

    # Regimes 2, 3, 4: [11/5, 3], [3, 6], and (6, infinity).
    assert_same(F(1, 12) - (t - 3) / t**2, (t - 6) ** 2 / (12 * t**2))
    assert -F(33, 5) / 6**2 + F(1, 18) < 0
    bounds = [
        F(1, 25) + F(17, 50) * (F(33, 5) / T_split + F(3, 18)) / 3,
        F(43, 5) ** 2 / 216 + F(9, 25) * (F(33, 5) / 3 + F(3, 18)) / 3,
        (F(33, 5) / 6 + F(6, 18)) ** 2 / 6,
    ]
    assert max(bounds) < F(7, 10)

    emit_domain(
        "jac_additional_stationary",
        kind="identities_and_four_regime_bounds",
        domain="0 < d_h < 2/25, lambda_d = 6/25 - d_h/10; duration regimes split at t = 11/5, 3, 6",
        exact_lower_after_11_5=str(exact_val),
        coarse_lower_after_11_5=str(coarse_val),
        upper_bounds_after_11_5=[str(b_val) for b_val in bounds],
    )


def main() -> None:
    require_assertions()
    verify_coordinates_and_taylor()
    verify_clocks_and_columns()
    verify_curvature_and_envelope()
    verify_affine_and_exterior()
    verify_switch_and_excess()
    verify_short_early_and_central()
    verify_additional_stationary()
    print("PASS cert_15_jacobi: all 7 exact Jacobi coordinate & sign verification suites passed.")


if __name__ == "__main__":
    main()
