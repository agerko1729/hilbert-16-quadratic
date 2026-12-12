"""Exact algebraic and polynomial certificates for Section 8 (Positive-definite determinant:
saddle charts and the middle gate).

Covers:
  - pos:chartlemma  : vector-field identities, nullcline correction, mechanical ODE, saddle U formula
  - pos:transfer    : transformed vector fields, determinants, shifts, scales and restricted velocities
  - pos:walllemma   : middle-chart angular wall coefficients and positivity identities
  - pos:midgate     : middle profile derivative, maximum, and right-slope threshold identities
  - pos:midpowers   : exact profile differentiation and all 10 positive-orthant curvature tests

Run:
  python -I -B certs/cert_08_posdef_middle.py [--domains]
"""
from __future__ import annotations

import os
import sys

if not __debug__:
    raise RuntimeError("Certificates require Python assertions enabled (do not pass -O).")

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _kernel import (  # noqa: E402
    ZZ,
    emit_domain,
    fmpz_mpoly_ctx,
    require_assertions,
    sympy_field,
)

require_assertions()


# ---------------------------------------------------------------------------
# Guarded homogeneous Horner pullback over exact FLINT integer polynomials
# ---------------------------------------------------------------------------

def _pull_flint(poly, axis: int, num, den):
    """Compute den^deg * poly(..., x_axis = num / den, ...) in fmpz_mpoly."""
    if type(poly) is int or not poly:
        return poly
    deg = int(poly.degrees()[axis])
    if deg == 0:
        return poly
    ctx = poly.context()
    parts: list[dict] = [{} for _ in range(deg + 1)]
    for powers, coeff in poly.terms():
        other = list(powers)
        deg_j = other[axis]
        other[axis] = 0
        parts[deg_j][tuple(other)] = coeff
    acc = ctx.from_dict(parts[-1])
    power = 1
    for coeffs in reversed(parts[:-1]):
        power = power * den
        acc = acc * num + ctx.from_dict(coeffs) * power
    return acc


def _assert_pos_flint(poly, faces: tuple[int, ...] = (), label: str = "") -> int:
    """Assert strictly positive integer coefficients and a term surviving all closed faces."""
    if type(poly) is int:
        assert poly > 0, f"Non-positive integer multiplier in {label}: {poly}"
        return 1
    assert poly and min(poly.coeffs()) > 0, f"Non-positive coefficient in {label}"
    if faces:
        assert any(
            all(powers[j] == 0 for j in faces) for powers, _ in poly.terms()
        ), f"Vanishes on required closed face {faces} in {label}"
    return len(poly)


def _guard_and_transform(poly, steps, faces: tuple[int, ...], factors, label: str):
    """Check strict positivity of each substitution denominator and listed original factor,
    then pull poly back through the ordered substitutions."""
    for idx in reversed(range(len(steps))):
        den = steps[idx][2]
        for step in steps[idx + 1 :]:
            den = _pull_flint(den, *step)
        _assert_pos_flint(den, faces, f"{label}:step_den[{idx}]")
    for k, fac in enumerate(factors):
        cur = fac
        for step in steps:
            cur = _pull_flint(cur, *step)
        _assert_pos_flint(cur, faces, f"{label}:factor[{k}]")
    objs = [v for _, n, d in steps for v in (n, d)] + list(factors)
    names = next((v.context().names() for v in objs if type(v) is not int), ())
    emit_domain(
        label,
        variables=list(names),
        zero_allowed=[names[j] for j in faces],
        steps=[[names[j], str(n), str(d)] for j, n, d in steps],
        positive_before_steps=[str(x) for x in factors],
    )
    out = poly
    for step in steps:
        out = _pull_flint(out, *step)
    return out


def _assert_zero(*exprs) -> None:
    for e in exprs:
        assert e == 0, f"Expected exact zero, got {str(e)[:120]}"


# ---------------------------------------------------------------------------
# 1. Chart identities, nullcline correction, mechanical ODE (pos:chartlemma)
# ---------------------------------------------------------------------------

def verify_chart_identities() -> None:
    """Verify Lemma pos:chartlemma identities directly from the vector field pos:frame."""
    _, q, g, b0, a1, a0, x, y, lam = sympy_field("q,g,b0,a1,a0,x,y,lam", ZZ)
    c = 1 + 2 * q
    k = 1 - q
    gamma = q * (1 + q) / c**2
    U = 1 - gamma * lam**2 / k

    def field_at(Y):
        return g + x * Y, a0 + a1 * x - x**2 + (b0 + lam * x) * Y + q * Y**2

    xdot, ydot = field_at(y)
    xdot0, ydot0 = field_at(-g / x)
    pbar, rbar = field_at(-(b0 + lam * x) / c)

    N = c * g - b0 * x - lam * x**2
    Qstar = (1 + q) * lam * pbar / (k * c) - rbar

    # Leading and linear coefficients of Q_* in x
    lead_Q = (Qstar - U * x**2 - ((1 + q) * (1 - 2 * q) * lam * b0 / (k * c**2) - a1) * x)
    # Check lead_Q is independent of x (constant term only)
    _assert_zero(lead_Q.diff(x))

    # P = -x^2 * ydot|_{xdot=0}, mechanical equation v_s = -x^{-2-q} N v - x^{-3-2q} P
    # Using x^q * d/dt(x^{-q}(y + g/x)) = ydot - g*xdot/x^2 - q*xdot*(y+g/x)/x
    _assert_zero(
        xdot0,
        c * pbar - N,
        ydot - g * xdot / x**2 - q * xdot * (y + g / x) / x - ydot0 + N * (y + g / x) / x,
        -x**2 * (ydot0 + Qstar) - gamma * (-lam * x**2 / k + b0 * x / q - c * g / (1 + q)) * N,
    )

    # Saddle eigenvalue ratio parameterization for U
    _, m, n = sympy_field("m,n", ZZ)
    qs = 1 / (1 + m)
    ks = 1 - qs
    cs = 1 + 2 * qs
    lam2 = (2 * ks + n) ** 2 / (ks + n)
    Us = 1 - qs * (1 + qs) * lam2 / (ks * cs**2)
    U_expected = (1 + m) ** 2 * (m - n) * (m * n + m + 2 * n) / (
        m * (m + 3) ** 2 * (m * n + m + n)
    )
    _assert_zero(Us - U_expected)

    emit_domain(
        "pos:chartlemma",
        domain="x>0, q>0, q!=1; saddle parameters m>n>0",
        identities=[
            "barP=N/c",
            "Q_* leading and linear coefficients",
            "pos:correction",
            "mechanical ODE",
            "U(m,n) formula",
        ],
    )


# ---------------------------------------------------------------------------
# 2. Affine transfers to middle (node) and alternate saddle (pos:transfer)
# ---------------------------------------------------------------------------

def verify_transfer_identities() -> None:
    """Push the field through both affine maps, then check the restricted velocities."""
    _, m, n, A, C1s, z, X, Y, E, F, G, H = sympy_field("m,n,A,C1s,z,X,Y,E,F,G,H", ZZ)
    q = 1 / (1 + m)
    k = m / (1 + m)
    c = 1 + 2 * q
    M = m + n
    h = m * n / M
    L0 = k + n
    t = 2 * k + n  # lambda * sqrt(L0)
    U = 1 - q * (1 + q) * t**2 / (L0 * k * c**2)
    v0 = (m - n) / (2 * m * n + 3 * M)
    u0 = (1 - v0) / 2
    p0 = m * u0 / (1 + m * v0)
    e_sad = (m - n) / (m * (n + 3))
    f_sad = 1 - 2 * e_sad

    # Measure y, X, Y, e0 and f0 in units d/sqrt(L0); time in sqrt(L0)/d.
    # Then x/d = X, the new y = X + Y/q + E, and G,H are the two scaled
    # constants in the original field. E,F are arbitrary scaled e0,f0.
    y = X + Y/q + E
    beta = F - 2*q*E  # b0*sqrt(L0)/d
    alpha = -(1+n)*E - beta  # a1*L0/d
    dx = G + X*y
    dy = H + alpha*X - L0*X**2 + (beta + t*X)*y + q*y**2
    dX, dY = dx, q*(dy - dx)
    _assert_zero(
        dX - (X**2 + (1 + m)*X*Y + E*X + G),
        dY - (Y**2 + (1 + n)*X*Y + F*Y + q*(H + beta*E + q*E**2 - G)),
    )

    # In each target use the same units, also multiplying xi by sqrt(scale).
    # Thus tilt = lambda'*sqrt(scale). Use the affine maps themselves to
    # differentiate, including the minus sign from reversing time.
    qs = 1/(1+n)
    S = 1 - qs + m
    targets = (
        (1+h, M, m-n, n*X - m*Y + h*(E-F), -X-Y-(n*E+m*F)/M, -M),
        (qs, S, 2*(1-qs)+m, -S*Y, -(1+n)*X-Y-F, -(1+n)*S),
    )

    def reverse_push(coord, vx, vy):
        return -(coord.diff(X)*vx + coord.diff(Y)*vy)

    for qp, scale, tilt, xi, eta, det in targets:
        first = reverse_push(xi, dX, dY) - xi*eta
        second = reverse_push(eta, dX, dY) - (-xi**2 + tilt*xi*eta)/scale - qp*eta**2
        # Residuals must be constant and affine, respectively.
        _assert_zero(
            first.diff(X), first.diff(Y),
            second.diff(X).diff(X), second.diff(X).diff(Y), second.diff(Y).diff(Y),
            xi.diff(X)*eta.diff(Y) - xi.diff(Y)*eta.diff(X) - det,
        )

    # Scale b0, e0, f0 and Y by sqrt(L0)/d, and a1 by 1/d.
    b0 = t * (1 - A)
    a1 = (1 + q) * (1 - 2 * q) * t**2 * (1 - A) / (k * c**2 * L0) - U * (1 - A - C1s)
    e0 = -(a1 * L0 + b0) / (1 + n)
    f0 = b0 + 2 * q * e0
    Yline = q * (-(b0 + t * z) / c - z - e0)

    s_mid = (2 * m * n + 3 * M) / (m + 3)
    s_sad = (n + 3) / (m + 3)
    p_mid = p0 * (1 - A + v0 * C1s)
    p_sad = (m - n) * (1 - A + f_sad * C1s) / ((m + 3) * (1 + n))

    for target, abscissa in zip(targets, (s_mid*(z-p_mid), S*s_sad*(z-p_sad))):
        xi = target[3]
        # xi is linear in X,Y,E,F. Restrict the same affine map to the line.
        _assert_zero(xi - X*xi.diff(X) - Y*xi.diff(Y) - E*xi.diff(E) - F*xi.diff(F))
        _assert_zero(z*xi.diff(X) + Yline*xi.diff(Y) + e0*xi.diff(E) + f0*xi.diff(F) - abscissa)

    # Divide restricted velocities by d^2 and test the D0 and C0 coefficients separately.
    for D0_val, C0_val in ((1, 0), (0, 1)):
        VX = -t * D0_val / (L0 * c)
        VY = q * (-(1 + q) * t**2 * D0_val / (k * L0 * c**2) - U * C0_val - VX)
        for idx, (qp, scale, tilt, xi, eta, _) in enumerate(targets):
            first = reverse_push(xi, VX, VY)
            second = reverse_push(eta, VX, VY)
            d2 = s_mid**2 / (M * L0) if idx == 0 else s_sad**2 * scale / L0
            w_e, w_f = (u0, v0) if idx == 0 else (e_sad, f_sad)
            cp = 1 + 2 * qp
            corr = (1 + qp) * tilt * first / ((1 - qp) * cp * scale) - second
            Up = 1 - qp * (1 + qp) * tilt**2 / ((1 - qp) * cp**2 * scale)
            _assert_zero(
                first + tilt * d2 * ((1 - w_e) * D0_val + w_e * C0_val) / cp,
                corr - Up * d2 * ((1 - w_f) * D0_val + w_f * C0_val),
            )

    emit_domain(
        "pos:transfer",
        domain="m>n>0",
        given="affine coordinate changes, reversed time and the field in pos:frame",
        checked="target vector-field forms and q', lambda', determinants, weights, shifts, scales and restricted velocities",
    )


# ---------------------------------------------------------------------------
# 3. Middle-chart angular wall identities (pos:walllemma)
# ---------------------------------------------------------------------------

def verify_wall_identities() -> None:
    """Verify Lemma pos:walllemma: wall coefficients d0, d1, kappa and positivity on m>n>0."""
    _, m, n, beta, alpha, G, H, x, t = sympy_field("m,n,beta,alpha,G,H,x,t", ZZ)
    M = m + n
    h = m * n / M
    q = 1 + h
    a = h / q
    v0 = (m - n) / (2 * m * n + 3 * M)
    j2 = n**2 / M
    b = n * (m - n) / M
    gamma = q * (1 + q) / (1 + 2 * q) ** 2
    U = 1 - gamma * (m - n) ** 2 / ((1 - q) * M)
    d1 = j2 * U / (1 + n)
    d0 = d1 + b * (1 - b * (1 + q) * (1 - 2 * q) / ((1 - q) * (1 + 2 * q) ** 2)) / (1 + n)
    kappa = d0 - d1
    # x=xi/d, t=j*eta/d, with time unit j/d.
    # beta=j*b0/d, alpha=j^2*a1/d, G=j*g/d^2, H=j^2*a0/d^2.
    # Derive D1 and C1 by restricting the actual field to divergence zero.
    def field_at(y):
        return G + x*y, H + alpha*x - j2*x**2 + (beta+b*x)*y + q*y**2

    dx, dt = field_at(t)
    c = 1 + 2*q
    pbar, rbar = field_at(-(beta+b*x)/c)
    corrected = (1+q)*b*pbar/((1-q)*c) - rbar
    D1 = (-c*pbar/b - x**2).diff(x)
    C1 = (corrected/(j2*U) - x**2).diff(x)
    B = (beta-alpha)/(1+n)

    _assert_zero(
        b - (2 * h - n),
        n * v0 - b / (2 * h + 3),
        m * v0 - (m - 2 * h) / (2 * h + 3),
        dx.diff(x) + dt.diff(t) - (beta + b*x + c*t),
        D1.diff(x), C1.diff(x),
        B - d0*D1 - d1*(C1-D1),
        # At fixed x+t+B, differentiation in t is partial_t - partial_x.
        (dx+dt).diff(t) - (dx+dt).diff(x) - (1+n)*(x+t+B),
        d0 + a * d1 - a,
        n * v0 - a * kappa - b * (n + 3) / ((1 + h) * (1 + n) * (2 * h + 3) ** 2),
        kappa - b * (1 - b * (h + 2) * (2 * h + 1) / (h * (2 * h + 3) ** 2)) / (1 + n),
        d1 - (n - h + gamma * b**2 / h) / (1 + n),
    )

    # Verify strict positivity of b, d1, kappa on m = n + s, n>0, s>0
    ctx = fmpz_mpoly_ctx.get(("n", "s"))
    nf, sf = ctx.gens()
    mf = nf + sf
    Mf = mf + nf
    # b = n*s / (2n + s) > 0 trivially.
    # kappa numerator (clearing (1+n)*h*(2h+3)^2 > 0):
    # h*(2h+3)^2 - b*(h+2)*(2h+1) with h = nf*mf/Mf, b = nf*sf/Mf
    # Multiply by Mf^3:
    num_kappa = (
        nf * mf * (2 * nf * mf + 3 * Mf) ** 2
        - nf * sf * (nf * mf + 2 * Mf) * (2 * nf * mf + Mf)
    )
    _assert_pos_flint(num_kappa, (), "pos:walllemma:kappa")
    # d1 > 0 since n - h = n^2/(m+n) > 0 and gamma*b^2/h > 0:
    num_nh = nf * Mf - nf * mf  # = nf^2 > 0
    _assert_pos_flint(num_nh, (), "pos:walllemma:n-h")

    emit_domain(
        "pos:walllemma",
        domain="m=n+s, n>0, s>0",
        identities=["restricted field gives D1,C1", "B=d0*D1+d1*(C1-D1)", "wall derivative",
                    "d0+a*d1=a", "n*v0-a*kappa", "kappa>0", "d1>0"],
    )


# ---------------------------------------------------------------------------
# 4. Middle-gate threshold identities (pos:midgate)
# ---------------------------------------------------------------------------

def verify_middle_thresholds() -> None:
    """Verify Lemma pos:midgate algebraic identities for phi, A_*, C_A."""
    _, a, A, B, x = sympy_field("a,A,B,x", ZZ)
    phi = x * (1 - 2 * a - a * x) / (a + x)
    A_star = 2 * (1 - 2 * a) / (3 - a)
    C_A = (1 - 2 * a - a * A) / (A + a)
    C_B = (1 - 2 * a - a * B) / (B + a)
    _assert_zero(
        phi.diff(x) - a * (1 + x) * (1 - 2 * a - x) / (a + x) ** 2,
        2 * C_A - (3 + C_A) * A - (1 + A) * (3 - a) * (A_star - A) / (A + a),
        B * C_B - phi - a * (B - x) * (C_B - x) / (a + x),
    )
    # This critical point is a maximum on x > 0 only when 0 < a < 1/2.
    # Evaluate phi at x = 1 - 2a.
    _, a2 = sympy_field("a", ZZ)
    x_max = 1 - 2 * a2
    phi_max = x_max * (1 - 2 * a2 - a2 * x_max) / (a2 + x_max)
    _assert_zero(phi_max - (1 - 2 * a2) ** 2)

    emit_domain(
        "pos:midgate",
        domain="0<a<1/2, A>0, x>0",
        identities=["phi_x", "phi(1-2a)=(1-2a)^2", "2C_A-(3+C_A)A", "Lambda-phi factorization"],
    )


# ---------------------------------------------------------------------------
# 5. Middle-chart curvature certificates (pos:midpowers)
# ---------------------------------------------------------------------------

def verify_middle_curvature() -> None:
    """Verify Lemma pos:midpowers: re-derive Z, J, P, Q_1 from the profiles and certify
    all 10 positive-orthant polynomial inequalities (3 left + 2 right, for B<A_* and B>=A_*)."""
    # Part A: Exact symbolic derivation of M, N, Z, J, P, Q_1 directly from P_Lambda, K
    _, a_s, A_s, B_s, C_s, x_s = sympy_field("a,A,B,C,x", ZZ)
    q_s = 1 / (1 - a_s)
    h_s = q_s - 1
    l_s = x_s - A_s
    w_s = 1 + x_s

    def slope_op(Y):
        """Given H = x^{-h} Y, compute -H'/h = x^2(Y - x Y_x / h) / ((x-A)(1+x))."""
        return x_s**2 * (Y - x_s * Y.diff(x_s) / h_s) / (l_s * w_s)

    def acc_op(f):
        """Return (f_x, f'' / x_omega^2)."""
        fx = f.diff(x_s)
        return fx, fx.diff(x_s) + ((2 + q_s) / x_s - 1 / w_s - 1 / l_s) * fx

    M_s = x_s**2 * (x_s - B_s) * (x_s - C_s) / (l_s * w_s**3)
    N_s = slope_op(a_s / l_s)
    _assert_zero(N_s - x_s**2 * (x_s - a_s * A_s) / (l_s**3 * w_s))

    # Check M_s equals slope_op((x + BC)/(1+x)) when C = (1 - 2a - aB)/(B + a)
    _, a2, A2, B2, x2 = sympy_field("a,A,B,x", ZZ)
    q2 = 1 / (1 - a2)
    h2 = q2 - 1
    C2 = (1 - 2 * a2 - a2 * B2) / (B2 + a2)
    M2_direct = x2**2 * (x2 - B2) * (x2 - C2) / ((x2 - A2) * (1 + x2) ** 3)
    Y_base = (x2 + B2 * C2) / (1 + x2)
    M2_from_profile = x2**2 * (Y_base - x2 * Y_base.diff(x2) / h2) / ((x2 - A2) * (1 + x2))
    _assert_zero(M2_direct - M2_from_profile)

    dm, am = acc_op(M_s)
    dn, an = acc_op(N_s)
    Z_printed = (
        (B_s + C_s + 3 - A_s) * x_s**3
        - 2 * (2 * A_s + B_s * C_s + B_s + C_s) * x_s**2
        + (A_s * B_s * C_s + 3 * A_s * B_s + 3 * A_s * C_s + B_s * C_s) * x_s
        - 2 * A_s * B_s * C_s
    )
    J_printed = (
        x_s**3 + 2 * A_s * (1 - a_s) * x_s**2 + A_s * (3 - a_s - a_s * A_s) * x_s - 2 * a_s * A_s**2
    )
    n0_s = 1 - a_s
    P_printed = (
        (4 - 3 * a_s) * l_s * w_s * Z_printed
        + n0_s * x_s * l_s * w_s * Z_printed.diff(x_s)
        - n0_s * x_s * (3 * w_s + 5 * l_s) * Z_printed
    )
    Q1_printed = (
        (4 - 3 * a_s) * l_s * w_s * J_printed
        + n0_s * x_s * l_s * w_s * J_printed.diff(x_s)
        - n0_s * x_s * (5 * w_s + 3 * l_s) * J_printed
    )
    _assert_zero(
        dm - x_s * Z_printed / (l_s**2 * w_s**4),
        dn + x_s * J_printed / (l_s**4 * w_s**2),
        am - P_printed / (n0_s * l_s**3 * w_s**5),
        an + Q1_printed / (n0_s * l_s**5 * w_s**3),
    )

    # Part B: Exact FLINT polynomial sign certificates on both boxes (B < A_* and B >= A_*)
    ctx = fmpz_mpoly_ctx.get(("a", "A", "B", "C", "x"))
    a, A, B, C, x = ctx.gens()
    l, w, n0 = x - A, 1 + x, 1 - a
    X = x**2 * (x - B) * (x - C)
    Y = x**2 * (x - a * A)
    Zx = X.derivative(4) * l * w - (w + 3 * l) * X
    Jx = (3 * w + l) * Y - Y.derivative(4) * l * w
    Z, rem_z = divmod(Zx, x)
    J, rem_j = divmod(Jx, x)
    assert rem_z == 0 and rem_j == 0
    P = (4 - 3 * a) * l * w * Z + n0 * x * l * w * Z.derivative(4) - n0 * x * (3 * w + 5 * l) * Z
    Q1 = (4 - 3 * a) * l * w * J + n0 * x * l * w * J.derivative(4) - n0 * x * (5 * w + 3 * l) * J

    F0 = l**4 * (3 * X * P - 5 * n0 * x * x * Z * Z)
    F1 = w**2 * l**2 * (3 * (Y * P - X * Q1) + 10 * n0 * x * x * Z * J)
    F2 = -(w**4) * (3 * Y * Q1 + 5 * n0 * x * x * J * J)
    L_b = A * (B - A) * (C - A)
    d_b = A + a
    left_forms = (F0, 2 * d_b * F0 + L_b * F1, d_b**2 * F0 + d_b * L_b * F1 + L_b**2 * F2)

    Y0 = l * w**3 - X
    # These reduced forms are positive on the algebraic boxes. Adding the
    # subtracted terms back requires Z,J,Y0>0, proved in Step 3 for x>=theta.
    sub = a * l * Z * Y0
    right_forms = (
        5 * n0 * x * x * Z * Z + 3 * Y0 * P - 12 * sub,
        Y0 * (P * J - Z * Q1) + (Y0 * J - Z * Y) * P - J * sub,
    )

    total_checked = 0
    for large in (False, True):
        regime = "B>=A_*" if large else "B<A_*"
        n_ast, d_ast = 2 * (1 - 2 * a), 3 - a
        num_A, den_A = (n_ast, d_ast) if large else (B, 1)
        b_step = (
            (2, n_ast + (1 - 2 * a) * B, d_ast + B)
            if large
            else (2, n_ast * B, 1 + d_ast * B)
        )
        faces = (2,) if large else ()

        for side, forms in (("left", left_forms), ("right", right_forms)):
            is_left = side == "left"
            if is_left:
                first = (4, A * x, 1 + x)
            elif large:
                first = (4, B + (1 - 2 * a) * x, 1)
            else:
                first = (4, 2 * C + (3 + C) * x, 3 + C)
            steps = [
                first,
                (1, num_A, den_A * (1 + A)),
                (3, 1 - 2 * a - a * B, B + a),
                b_step,
                (0, a, 2 * (1 + a)),
            ]
            factors = (1 - a, A + a, B + a, x, 1 + x, A - x if is_left else x - A)
            counts = []
            for idx, poly in enumerate(forms):
                lbl = f"pos:midpowers:{regime}:{side}[{idx}]"
                out = _guard_and_transform(poly, steps, faces, factors, lbl)
                if (not is_left) and large and idx == 0:
                    out = out * (1 + x) ** 7
                assert out.degrees()[3] == 0, f"Variable C not eliminated in {lbl}"
                counts.append(_assert_pos_flint(out, faces, lbl))
                total_checked += 1
            print(f"  pos:midpowers {regime:6s} {side:5s} -> term counts {counts}")
    assert total_checked == 10


def run_all() -> None:
    require_assertions()
    print("Running cert_08_posdef_middle.py ...")
    verify_chart_identities()
    verify_transfer_identities()
    verify_wall_identities()
    verify_middle_thresholds()
    verify_middle_curvature()
    print("cert_08_posdef_middle.py: ALL checks passed (identities + 10 curvature certificates).")


if __name__ == "__main__":
    run_all()
