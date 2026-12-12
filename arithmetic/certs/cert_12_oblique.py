"""Exact algebraic certificate for Section 12 (Oblique projections of a single neutral orbit).

Checks selected exact rational identities, polynomial positivity certificates,
Taylor height estimates, and tensor-Bernstein closed-cube checks for Lemmas
proj:units, proj:lower, proj:plus, proj:upper, proj:valley, proj:shift, and
Proposition proj:flights.

Zero floating-point arithmetic. Fails fast under python -O.
"""
from __future__ import annotations

import pathlib
import sys
from math import comb, factorial, prod

if not __debug__:
    raise RuntimeError("Certificates require Python assertions enabled (do not pass -O).")

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from _kernel import (
    Fraction,
    QQ,
    assert_eq_zero,
    assert_same,
    emit_domain,
    fmpz_mpoly_ctx,
    require_assertions,
    sp,
    sympy_field,
)


# ---------------------------------------------------------------------------
# Exact FLINT polynomial pullback and denominator-guard primitives
# ---------------------------------------------------------------------------

def _pull_flint(f, axis: int, num, den):
    """Homogeneous Horner evaluation of den^deg * f(..., axis=num/den, ...)."""
    if type(f) is int or not f:
        return f
    degree = int(f.degrees()[axis])
    if not degree:
        return f
    ctx = f.context()
    parts: list[dict] = [{} for _ in range(degree + 1)]
    for powers, coeff in f.terms():
        other = list(powers)
        deg_axis = other[axis]
        other[axis] = 0
        parts[deg_axis][tuple(other)] = coeff
    acc = ctx.from_dict(parts[-1])
    power = 1
    for coeffs in reversed(parts[:-1]):
        power = power * den
        acc = acc * num + ctx.from_dict(coeffs) * power
    return acc


def _assert_positive_flint_faces(f, faces: tuple[int, ...] = (), label: object = "") -> int:
    """Verify strict positivity of every nonzero coefficient and survival on closed faces."""
    if type(f) is int:
        assert f > 0, f"Nonpositive integer multiplier in {label}: {f}"
        return 1
    assert f, f"Zero polynomial in {label}"
    coeffs = f.coeffs()
    assert min(coeffs) > 0, f"Nonpositive coefficient in {label}"
    if faces:
        assert any(all(p[j] == 0 for j in faces) for p, _ in f.terms()), (
            f"Polynomial vanishes on closed face {faces} in {label}"
        )
    return len(coeffs)


def guard_and_transform_flint(
    f,
    steps: list[tuple[int, object, object]],
    faces: tuple[int, ...] = (),
    factors: tuple[object, ...] = (),
    label: object = "",
):
    """Check positivity of each step denominator and each supplied factor,
    emit a structured DOMAIN record, and return the transformed FLINT polynomial.
    """
    for idx in reversed(range(len(steps))):
        den = steps[idx][2]
        for step in steps[idx + 1 :]:
            den = _pull_flint(den, *step)
        _assert_positive_flint_faces(den, faces, label=(label, "step_den", idx))
    for fac_idx, fac in enumerate(factors):
        cur = fac
        for step in steps:
            cur = _pull_flint(cur, *step)
        _assert_positive_flint_faces(cur, faces, label=(label, "factor", fac_idx))

    objs = [x for _, n, d in steps for x in (n, d)] + list(factors)
    names = next((list(x.context().names()) for x in objs if type(x) is not int), [])
    emit_domain(
        str(label),
        variables=names,
        zero_allowed=[names[j] for j in faces],
        steps=[[names[j], str(n), str(d)] for j, n, d in steps],
        positive_before_steps=[str(x) for x in factors],
    )
    out = f
    for step in steps:
        out = _pull_flint(out, *step)
    return out


def assert_positive_simultaneous_sympy(
    expr,
    sym_vars: tuple[sp.Symbol, ...],
    ring,
    subs: list[tuple[object, object]],
    faces: tuple[int, ...],
    label: object,
) -> tuple[int, int]:
    """Verify rational expression positivity via simultaneous rational substitution
    into a FLINT polynomial ring, checking every substitution denominator and both
    reduced numerator and denominator signs (including closed faces).
    """
    one = ring.constant(1)
    for idx, (_, d) in enumerate(subs):
        _assert_positive_flint_faces(d, faces, label=(label, "sim_den", idx))

    names = list(ring.names())
    emit_domain(
        str(label),
        variables=names,
        zero_allowed=[names[j] for j in faces],
        simultaneous=[[str(v), str(n), str(d)] for v, (n, d) in zip(sym_vars, subs)],
    )

    def check_poly(poly_expr) -> tuple[int, int]:
        poly = sp.Poly(poly_expr, *sym_vars, domain=sp.ZZ)
        powers = [
            [(one * n) ** i * (one * d) ** (deg - i) for i in range(deg + 1)]
            for (n, d), deg in zip(subs, poly.degree_list())
        ]
        total = ring.constant(0)
        for exps, coeff in poly.terms():
            term = ring.constant(int(coeff))
            for row, deg_i in zip(powers, exps):
                term *= row[deg_i]
            total += term
        terms = total.to_dict()
        assert terms, f"Zero transformed polynomial in {label}"
        if faces:
            assert any(all(e[t] == 0 for t in faces) for e in terms), (
                f"Boundary term missing on faces {faces} in {label}"
            )
        vals = list(terms.values())
        if all(v > 0 for v in vals):
            return 1, len(vals)
        if all(v < 0 for v in vals):
            return -1, len(vals)
        raise AssertionError(f"Mixed signs in {label}: {len(vals)} terms")

    num_expr, den_expr = sp.factor(expr).as_numer_denom()
    n_sign, n_terms = check_poly(num_expr)
    d_sign, d_terms = check_poly(den_expr)
    assert n_sign == d_sign, f"Negative sign in {label}"
    return n_terms, d_terms


# ---------------------------------------------------------------------------
# Exact tensor-product Bernstein certification on closed unit cubes
# ---------------------------------------------------------------------------

def _bernstein_weights(poly, degrees: list[int]) -> dict[tuple[int, ...], Fraction]:
    """Return each Bernstein coefficient multiplied by prod_i binom(degrees[i], k_i)."""
    values: dict[tuple[int, ...], Fraction] = {
        t: Fraction(int(c.numerator), int(c.denominator))
        for t, c in poly.items()
    }
    for axis, deg in enumerate(degrees):
        out: dict[tuple[int, ...], Fraction] = {}
        for powers, val in values.items():
            if not val:
                continue
            j = powers[axis]
            for k in range(j, deg + 1):
                key = powers[:axis] + (k,) + powers[axis + 1 :]
                out[key] = out.get(key, Fraction(0)) + val * comb(deg - j, k - j)
        values = out
    return values


def assert_positive_bernstein_cube(label: str, value) -> Fraction:
    """Certify strict positivity of a reduced rational function on [0,1]^d by
    checking that all denominator Bernstein weights share one strict sign and
    the minimum numerator/denominator weight ratio is strictly positive.
    """
    num, den = value.numer, value.denom
    degrees = [max(n, d) for n, d in zip(num.degrees(), den.degrees())]
    left = _bernstein_weights(num, degrees)
    right = _bernstein_weights(den, degrees)
    count = prod(n + 1 for n in degrees)
    assert len(right) == count and (
        min(right.values()) > 0 or max(right.values()) < 0
    ), f"Denominator lacks uniform strict Bernstein sign in {label}"
    floor = min(left.get(k, Fraction(0)) / v for k, v in right.items())
    assert floor > 0, f"Nonpositive Bernstein floor in {label}: {floor}"
    emit_domain(
        label,
        cube=f"[0,1]^{len(degrees)}",
        degrees=degrees,
        count=count,
        lower=str(floor),
    )
    return floor


def _eval_rational_exact(f, *args: Fraction) -> Fraction:
    """Exact evaluation of a reduced SymPy rational-field element at rational points."""
    def _eval_poly(p) -> Fraction:
        return sum(
            (
                Fraction(int(c.numerator), int(c.denominator))
                * prod((x**k for x, k in zip(args, e)), start=Fraction(1))
                for e, c in p.items()
            ),
            Fraction(0),
        )

    return _eval_poly(f.numer) / _eval_poly(f.denom)


# ---------------------------------------------------------------------------
# 1. Oblique coordinates, residue bounds, and upper slope identities
# ---------------------------------------------------------------------------

def check_oblique_identities_and_residues() -> int:
    """Check coordinate, residue and chord identities for proj:units, proj:lower,
    proj:plus, proj:upper and proj:shift, and the complementary root formula
    for proj:flights. The paper supplies the domains and the flight comparison.
    """
    count = 0

    # --- Lemma proj:units: before the ordinate sign change, for general B0 ---
    x, y, q, A_o, r, e_sym, j_o, B0 = sp.symbols("x y q A_o r e_sym j_o B0")
    k = 1 - q
    d_o = 1 - A_o
    t_s = 1 / (1 + 2 * q)
    g_o = A_o * t_s
    C = k * r**2 - B0 * r
    c = B0 + (2 * q - 1) * r
    f_shift = -(d_o * r + e_sym) / c
    X_expr = q * x + (B0 - k * r) * y + d_o + q * f_shift
    Y_expr = r * y - x + f_shift
    dx = q * x**2 + (d_o + B0 * y) * x + C * y**2 + e_sym * y + j_o
    dy = x * y + g_o
    dY = r * dy - dx
    assert_eq_zero(dY - X_expr * Y_expr - (r * g_o - j_o - f_shift * (d_o + q * f_shift)))
    count += 1

    # Check the determinant for general B0 and the quadratic part at B0 = 1.
    jac_det = sp.Matrix([X_expr, Y_expr]).jacobian([x, y]).det()
    assert_same(jac_det, c)
    count += 1

    X_sym, Y_sym = sp.symbols("X_sym Y_sym")
    sol_xy = sp.solve([X_expr.subs(B0, 1) - X_sym, Y_expr.subs(B0, 1) - Y_sym], [x, y])
    dX_sub = sp.factor((q * dx + (1 - k * r) * dy).subs(B0, 1).subs(sol_xy))
    dX_poly = sp.Poly(dX_sub, X_sym, Y_sym)
    Q_exp = r / c.subs(B0, 1)
    for mon, target in (
        ((2, 0), Q_exp),
        ((1, 1), 2 * q * Q_exp - 1 - q),
        ((0, 2), q * (q * Q_exp - 1)),
    ):
        assert_same(dX_poly.coeff_monomial(mon), target)
        count += 1

    # --- Lemma proj:lower: wall factorization at (1/P, A) ---
    h, A_l = sp.symbols("h A_l")
    P_l = 2 * h + 3
    B_l = 2 * h * q + q - 1
    u_N = h * q / B_l
    gamma_l = (h + 1) * (h + 2) / P_l**2
    b1_l = (gamma_l - u_N * (1 - u_N)) / h
    j_l = A_l / (1 - A_l)
    c_star = 1 - (2 * h + 1) * u_N / h
    wall_rhs = c_star * (A_l * u_N / h + 1 / P_l) - (1 + A_l) * (gamma_l / (h + 1) - u_N**2 / h)
    wall_diff = b1_l * h / ((1 + j_l) * (h - j_l)) - wall_rhs
    wall_expected = (
        (P_l * A_l * u_N - h)
        * (P_l * ((2 * h + 1) * u_N - h) * A_l - 2 * h * (P_l * u_N - h - 1))
        / (h**2 * P_l**2 * ((h + 1) * A_l - h))
    )
    assert_same(wall_diff, wall_expected)
    count += 1

    # --- Lemma proj:plus: oblique chart identities in (a, q, l, v, A) ---
    a, l_v, v_v, A_s = sp.symbols("a l_v v_v A_s")
    P = 2 * a - 1
    w = (1 - 2 * q) * a - 1
    r_u = a / w
    B_u = 1 + q + 2 * a * q
    C_u = k * r_u**2 - r_u
    beta = t_s**2 * P * B_u / w**2 * (l_v + 1) * (v_v + 1) / (1 + A_s)
    alpha = t_s**2 * P * B_u / w**2 * (l_v - A_s) * (A_s - v_v) / (1 + A_s)
    f_u = w * ((1 - A_s) * (C_u + (1 + q) * t_s**2 + r_u) - beta - alpha)
    u_coord = (t_s * (A_s - 1) - f_u) / (r_u + t_s)
    x0, y0 = (1 + v_v) / (l_v - v_v), (A_s - v_v) / (l_v - v_v)
    S_u, H_u = t_s * P / (1 + A_s), t_s * (a + q)
    b0 = P * t_s * q
    b_u = (u_coord - l_v) / (l_v - v_v)
    mu_u = (1 + a) * q * (1 + a * q) / B_u**2
    for expr in (
        b_u - b0 - (a - S_u) * x0 - (t_s * w - S_u) * y0,
        k * C_u + q * (1 + q) * t_s**2 - (a + q) * t_s**2 * B_u / w**2,
        a * (a - 1) / P**2 - mu_u - (a + q) * w / (P**2 * B_u**2),
        4 * mu_u - 1 + k**2 / B_u**2,
        r_u + t_s - t_s * P / w,
        H_u + b0 - a,
        (b_u - b0) / H_u - (x0 - y0 + P * (1 - 2 * q) * y0 / (a + q) - (S_u - b0) * (x0 + y0) / H_u),
        (P / 5 - b0) / H_u - P * (1 - 3 * q) / (5 * (a + q)),
        a + t_s * w - t_s * P,
    ):
        assert_eq_zero(expr)
        count += 1

    # proj:plus, Step 1. The means can sample z on either side of k.
    k0, p0, z = sp.symbols("k0 p0 z")
    linear = k0 * p0 - (k0 + p0 - 1) * z
    gm = p0 * (1 - z) * linear / (k0 * (z - p0)**2)
    f = (1 - z) * (k0 - z) / k0
    quad = z**2 - (k0 + 2 * p0) * z + p0 * (1 + k0)
    assert_same(linear, (1 - z) * k0 * p0 + z * (1 - k0) * (1 - p0))
    assert_same(gm - f, z * (1 - z) * quad / (k0 * (z - p0)**2))
    assert_same(quad, p0 * (1 - k0) + (k0 - z) * (2 * p0 - z))
    count += 3
    emit_domain(
        "proj:plus pointwise comparison for the weighted means",
        region="0<k,p0,z<1, z!=p0, 2*p0>=k",
        branches="z<k: quad>0; z>=k: gm>0>=f",
    )

    # --- Lemma proj:plus: residue-sum bound (proj:pole) ---
    u_r, v1, xi, J_r, rho, d_r = sp.symbols("u_r v1 xi J_r rho d_r")
    D_r = 1 / (1 - u_r + v1)
    diff_b = (u_r - v1 + J_r * v1 - xi * (u_r + v1)) * D_r
    lhs_pole = (1 - (1 - diff_b) * D_r) / D_r**2
    rhs_pole = (u_r - v1) ** 2 + J_r * v1 - xi * (u_r + v1)
    for expr in (
        lhs_pole - rhs_pole,
        rhs_pole.subs(xi, u_r + v1) - (J_r - 4 * u_r) * v1,
        rhs_pole.subs({xi: rho, u_r: rho + d_r}) - (d_r - v1) ** 2 - rho * d_r - (J_r - 3 * rho) * v1,
    ):
        assert_eq_zero(expr)
        count += 1
    emit_domain(
        "proj:pole residue-sum bound",
        region="u_r,v1>0, 1-u_r+v1>0, J_r>5*rho>0, xi<min(rho,u_r+v1)",
        branches="u_r<=rho or u_r=rho+d_r with d_r>=0",
    )

    # proj:upper, Step 1. Substitute y=Yt*u into the chord integral.
    # After dividing by Yt^(2a+1), the weight on [0,1] is u^(2a-1).
    Yt, K, u = sp.symbols("Yt K u")
    chord = sp.Poly((1 - u) * (Yt * u - K), u)
    moment = sum(coeff / (2*a + j) for (j,), coeff in chord.terms())
    assert_same(moment, 2 * (a*Yt - (a+1)*K) / (2*a * (2*a+1) * (2*a+2)))
    count += 1
    emit_domain(
        "proj:upper normalized chord integral",
        region="a>0, Yt>0, K>1",
        moment="2*(a*Yt-(a+1)*K)/(2*a*(2*a+1)*(2*a+2))",
    )

    # --- Lemma proj:upper: w<0 slope polynomial and proj:highG decomposition ---
    v_a = sp.symbols("v_a")
    a_v = 1 + v_a
    u_w = a_v - (2 * a_v - 1) / sp.Integer(8)
    poly_w = sp.expand(128 * (27 * u_w * (a_v + 2) ** 2 - 4 * (3 * a_v + 1) * (3 - a_v) * (u_w + 1) ** 3))
    expected_w = 216 + 2322 * v_a + 7641 * v_a**2 + 9774 * v_a**3 + 4428 * v_a**4 + 648 * v_a**5
    assert_same(poly_w, expected_w)
    count += 1

    b_s, z_s, ell_s, U_s, V_s = sp.symbols("b_s z_s ell_s U_s V_s")
    p_s = 1 + a
    K_s = 1 + 1 / b_s
    y_s = 1 + 1 / z_s
    B_fn = lambda s_pt: (p_s * s_pt - a * y_s) / (y_s - s_pt) ** 2
    actual_slope = y_s**2 * (p_s * ell_s + U_s * B_fn(1) + V_s * B_fn(K_s)) / ((y_s - 1) * (y_s - K_s))
    D0_s = (1 + z_s) ** 2 * (a - b_s - z_s)
    T_s = (1 + z_s) ** 2 / (b_s - z_s)
    M_s = (1 + z_s) ** 2 * z_s * ((p_s + b_s) * z_s - a * b_s) / (b_s - z_s) ** 3
    Delta_s = ell_s - b_s * (a - b_s) * U_s / p_s
    assert_same(actual_slope, b_s * (U_s * D0_s + p_s * Delta_s * T_s + b_s * V_s * M_s))
    count += 1

    # --- Proposition proj:flights Step 4: complementary root exponent a_- ---
    r_plus = a / w
    r_minus = 1 / k - r_plus
    c_minus = 1 - (1 - 2 * q) * r_minus
    a_minus = -r_minus / c_minus
    assert_same(a_minus, (1 + q * a) / ((1 - 2 * q) * a - q))
    assert_same(
        (1 - 2 * q) * ((1 - 2 * q) * a - q) - q * (1 + q * a),
        (1 - q) * ((1 - 3 * q) * a - 2 * q),
    )
    count += 2

    # --- Lemma proj:shift: angle identity (proj:angle) ---
    u_ang = (P + (a - 2) * b0) / (P * (1 + b0))
    assert_same(u_ang, (1 + k / B_u) / 2)
    assert_same(a * (a - 1) / P**2 - u_ang * (1 - u_ang), (a - b0) * (a - 1 - 2 * b0) / (P**2 * (1 + b0) ** 2))
    count += 2

    return count


# ---------------------------------------------------------------------------
# 2. Valley slope shape: lower pair and upper pair exterior derivatives/powers
# ---------------------------------------------------------------------------

def check_valley_slopes() -> int:
    """Verify the lower-pair decomposition (proj:lowG) and all exterior
    derivative and inverse-power curvature tests for Lemma proj:valley.
    """
    tests = 0

    # --- Lower pair ---
    h, j_sym, Z = sp.symbols("h j_sym Z")
    P_l = 2 * h + 3
    f1 = Z**2 * (h - 1 - j_sym - Z) / (h - j_sym)
    f2 = (1 + j_sym) * Z**2 / (j_sym - Z)
    f3 = f2 + 2 * j_sym * (1 + j_sym) / (h * P_l) * (1 + Z) * Z**2 * ((h + 1 + j_sym) * Z - h * j_sym) / (j_sym - Z) ** 3
    H_log = -(h + 3) / Z + (h - 1) / (1 + Z) + 1 / (Z - j_sym)
    ratio_f1 = (7 * h - 1) / (9 * h + 4)
    gap_l = j_sym * (1 + j_sym) / 5

    # Exact slope identity (proj:lowG)
    a_res, b_res = sp.symbols("a_res b_res")
    y_l = Z / (1 + Z)
    A_l = j_sym / (1 + j_sym)
    delta_l = 1 - b_res * (1 + j_sym) * (h - j_sym) / h
    eta_l = a_res * P_l / (2 * A_l)
    lhs_low = (
        y_l**2
        / ((A_l - y_l) * (1 - y_l))
        * (h - b_res * (h - (h + 1) * y_l) / (1 - y_l) ** 2 + a_res * ((h + 1) * y_l - h * A_l) / (A_l - y_l) ** 2)
        / h
    )
    assert_same(lhs_low, (1 - delta_l) * f1 + (delta_l - eta_l) * f2 + eta_l * f3)
    tests += 1

    ring_low = fmpz_mpoly_ctx.get(("s", "u", "v"))
    s_r, u_r, v_r = ring_low.gens()
    HH = 2 + 5 * s_r + u_r
    subs_low = [(HH, 2), (s_r, 1), (s_r * (HH + 1 + v_r), HH + 3 + 2 * s_r + v_r)]
    for f_expr, shift, name in (
        (f1, ratio_f1 * f1, "lower_f1"),
        (f2, gap_l, "lower_f2"),
        (f3, gap_l, "lower_f3"),
    ):
        curv = 3 * (f_expr - shift) * sp.factor(f_expr.diff(Z, 2) - H_log * f_expr.diff(Z)) - 5 * f_expr.diff(Z) ** 2
        assert_positive_simultaneous_sympy(f_expr - shift, (h, j_sym, Z), ring_low, subs_low, (2,), f"{name}_bound")
        assert_positive_simultaneous_sympy(f_expr.diff(Z), (h, j_sym, Z), ring_low, subs_low, (2,), f"{name}_slope")
        assert_positive_simultaneous_sympy(curv, (h, j_sym, Z), ring_low, subs_low, (2,), f"{name}_power")
        tests += 3

    # --- Upper pair ---
    a, b, z = sp.symbols("a b z")
    D0 = (1 + z) ** 2 * (a - b - z)
    T = (1 + z) ** 2 / (b - z)
    M = (1 + z) ** 2 * z * ((1 + a + b) * z - a * b) / (b - z) ** 3
    N = (1 + a) * (a - b) * T + (1 + b) * M
    H_up = 1 / (z - b) - (a + 2) / z + (a - 2) / (1 + z)

    ring_up = fmpz_mpoly_ctx.get(("u", "b", "v"))
    u_g, b_g, v_g = ring_up.gens()
    an = 1 + 5 * b_g + u_g
    ad = ring_up.constant(2)

    region_subs = {
        "outer": ([(an, ad), (b_g, ring_up.constant(1)), (b_g * v_g, 1 + v_g)], ()),
        "lower": ([(an, ad), (b_g, ring_up.constant(1)), (b_g * an, 2 * ad * (1 + b_g) * (1 + v_g) + an)], (2,)),
        "upper": (
            [(an, ad), (b_g, ring_up.constant(1)), (b_g * an * (1 + v_g), 2 * ad * (1 + b_g) + (1 + v_g) * an)],
            (2,),
        ),
    }

    for f_expr, name in ((D0, "upper_D0"), (T, "upper_T"), (N, "upper_N")):
        L_f = sp.factor(f_expr.diff(z, 2) - H_up * f_expr.diff(z))
        P_shifted = 3 * (f_expr - f_expr.subs(z, 0)) * L_f - 5 * f_expr.diff(z) ** 2
        regions = ("lower", "upper") if name == "upper_N" else ("outer",)
        for reg in regions:
            subs_r, faces_r = region_subs[reg]
            assert_positive_simultaneous_sympy(f_expr.diff(z), (a, b, z), ring_up, subs_r, faces_r, f"{name}_dz_{reg}")
            assert_positive_simultaneous_sympy(P_shifted, (a, b, z), ring_up, subs_r, faces_r, f"{name}_P0_{reg}")
            tests += 2

    return tests


# ---------------------------------------------------------------------------
# 3. Reference slope shift tests for q <= 3/16
# ---------------------------------------------------------------------------

def check_shift_low_q() -> int:
    """Verify the shifted power tests for Lemma proj:shift in the two low-q
    ranges q <= 9/50 and 9/50 < q <= 3/16.
    """
    ctx = fmpz_mpoly_ctx.get(["a", "b", "z"])
    a, b, z = ctx.gens()
    p, P = 1 + a, 2 * a - 1

    w = b - z
    s_pol = z * (1 + z)
    H_pol = -s_pol - (a + 2) * w * (1 + z) + (a - 2) * w * z
    D_pol = (1 + z) ** 2 * (a - b - z) * w**3
    T_pol = b * (1 + z) ** 2 * w**2
    N_pol = p * (a - b) * T_pol + b * (1 + b) * (1 + z) ** 2 * z * ((p + b) * z - a * b)

    tests = 0
    for reg in (0, 1):
        if reg == 0:
            lam_n, lam_d = 2 * a - b + 1, 2 * a * (a - b)
        else:
            lam_n, lam_d = 43 * a + 35 * b + 25, 50 * a * a
        first = (2, b * lam_d * (1 + z), lam_d * (1 + z) + lam_n * (1 + b))
        for part in (0, 1):
            if part == 0:
                v_cut, h_cut = b, 1
            elif reg == 0:
                v_cut, h_cut = 9 * P, 68
            else:
                v_cut, h_cut = 3 * P, 22
            top = (a - 2) * p * (h_cut + v_cut) ** 2
            bottom = 9 * (h_cut * a - v_cut) * (h_cut * (a - 1) - 2 * v_cut)

            if reg == 0:
                second = (
                    (1, P * (68 + 9 * b * (a + 4)), 68 * (1 + b) * (a + 4))
                    if part == 0
                    else (1, P * (9 * 5 + 68 * b), 68 * 5 * (1 + b))
                )
                last = (0, 32 + 9 * a, 9)
            else:
                second = (
                    (1, P * (9 * 22 + 3 * 68 * b), 68 * 22 * (1 + b))
                    if part == 0
                    else (1, P * (3 * 5 + 22 * b), 22 * 5 * (1 + b))
                )
                last = (0, 10 + 3 * a, 3)

            faces = (1,) if part == 1 else ()
            factors_remove = (w, z, 1 + z, b, 1 + b, a, p, a - b)
            factors_guard = factors_remove + (bottom, lam_d)

            for name, Y_pol, denom_scale in (("D0", D_pol, a - b), ("T", T_pol, 1), ("N", N_pol, p * (a - b))):
                d_pol = w * Y_pol.derivative(2) + 3 * Y_pol
                dd_pol = s_pol * (w * d_pol.derivative(2) + 4 * d_pol) - H_pol * d_pol
                val_pol = bottom * Y_pol - top * denom_scale * w**3
                power = 3 * val_pol * dd_pol - 5 * s_pol * bottom * d_pol * d_pol
                for fac in factors_remove:
                    while power and not power % fac:
                        power //= fac
                label = f"proj:shift_low_q_{name}_r{reg}_p{part}"
                transformed = guard_and_transform_flint(power, [first, second, last], faces, factors_guard, label)
                _assert_positive_flint_faces(transformed, faces, label=label)
                tests += 1

    return tests


# ---------------------------------------------------------------------------
# 4. High-q launch speed, force comparison, Taylor height, and power tests
# ---------------------------------------------------------------------------

def _line_quadratic(a, b, K, m, r, J0, A, kappa, nu):
    """Normal-velocity coefficients on L=J0*(kappa+nu*d), d=b*(K-y)."""
    R0 = kappa * (J0 * (kappa - nu * b * K / a) - A)
    R1 = nu * ((2 + 1 / a) * kappa * J0 - 2 * A - nu * b * K * J0 / a) - a * m * (1 - kappa)
    R2 = nu * (nu * J0 * (1 + 1 / a) + a * (m - r))
    return R0, R1, R2


def check_shift_high_q_and_height() -> int:
    """Verify the launch-speed, sloping-line, force-comparison, Taylor-height,
    shifted-power, and independent tensor-Bernstein closed-cube checks for
    Lemma proj:shift in 3/16 < q < 1/5.
    """
    tests = 0

    # --- Part A: Elementary exact rational bounds (Step 4 & Step 5) ---
    assert Fraction(7633, 10000) ** 5 < Fraction(11, 8) ** 5 * Fraction(3, 8) ** 3 < Fraction(7634, 10000) ** 5
    assert Fraction(11, 8) ** 5 * Fraction(3, 8) ** 3 < Fraction(23, 30) ** 5
    assert Fraction(13, 15) * Fraction(2, 3) > Fraction(1, 2)
    assert -Fraction(3, 11) + Fraction(1, 6) < -Fraction(9, 4) / (Fraction(1, 2) * 77)
    assert Fraction(23, 30) + Fraction(1, 300) == Fraction(77, 100) < 1 - Fraction(4, 77)
    assert sum(Fraction(1, factorial(j)) for j in range(4)) + Fraction(5, 4 * 24) < Fraction(11, 4)
    assert Fraction(11, 4) * (Fraction(3, 4) + Fraction(10, 147)) < Fraction(9, 4)
    assert sum(Fraction(9, 7) ** j / factorial(j) for j in range(6)) > 1 + Fraction(18, 7)
    tests += 8

    # --- Part B: Direct mechanical, wall, chord, and D0 identities from proj:neg ---
    x_s, y_s, a_s, K_s, e_s, j_s, u_s, b_s, s_s = sp.symbols("x y a K e j u b s")
    p_s, P_s = a_s + 1, 2 * a_s - 1
    mu_s, gamma_s = u_s * (1 - u_s), a_s * (a_s - 1) / P_s**2
    dx_s = -a_s * x_s**2 + (1 + K_s - y_s) * x_s - mu_s * y_s**2 / p_s + e_s * y_s + j_s
    dy_s = x_s * y_s - K_s / P_s
    R_s = dx_s.subs(x_s, K_s / (P_s * y_s))
    U_s = R_s.subs(y_s, 1) / (K_s - 1)
    V_s = -R_s.subs(y_s, K_s) / (K_s - 1)
    delta_s = (y_s - 1) * (y_s - K_s) / y_s
    ddy_s = dy_s.diff(x_s) * dx_s + dy_s.diff(y_s) * dy_s
    assert_eq_zero(ddy_s + (a_s - 1) * dy_s**2 / y_s + delta_s * dy_s - y_s * R_s)
    prim_s = 1 / p_s - (1 + K_s) / (a_s * y_s) + K_s / ((a_s - 1) * y_s**2)
    assert_eq_zero(p_s * y_s * prim_s + y_s**2 * prim_s.diff(y_s) - delta_s)
    expected_W = gamma_s * prim_s - (gamma_s - mu_s) / p_s + U_s / (y_s - 1) + V_s / (y_s - K_s)
    assert_eq_zero(expected_W + R_s / (y_s * delta_s))
    assert_eq_zero(e_s + U_s + V_s - (1 + K_s) * ((a_s - 1) / P_s**2 + mu_s / p_s))
    poly_h = (a_s * b_s * (y_s - 1) * (y_s - K_s) / K_s).subs(y_s, K_s * (1 + s_s / a_s)).subs(K_s, 1 + 1 / b_s)
    assert_eq_zero(poly_h - s_s * (1 + (1 + b_s) * s_s / a_s))
    assert_eq_zero((dy_s / y_s).subs(y_s, K_s) - (x_s - 1 / P_s))
    r_star = -u_s / p_s
    m_star = -1 - (2 * a_s + 1) * r_star
    wall_x = r_star * y_s - ((1 + K_s) * r_star + e_s) / m_star
    assert_eq_zero((dx_s - r_star * dy_s).subs(x_s, wall_x).diff(y_s))
    J_sym = sp.Symbol("J")
    launch_x = 1 / P_s + J_sym / (a_s**2 * b_s)
    normal_y = (dx_s - r_star * dy_s).subs(x_s, launch_x + r_star * (y_s - K_s))
    A_star = a_s * b_s * (u_s * K_s / p_s - 1 / P_s)
    assert_eq_zero(normal_y.diff(y_s) - m_star * (launch_x - r_star * K_s) - (1 + K_s) * r_star - e_s)
    assert_eq_zero(normal_y.subs(y_s, K_s) - R_s.subs(y_s, K_s) + J_sym * (J_sym - A_star) / (a_s**3 * b_s**2))
    kernel_D0 = b_s * (a_s - b_s) / p_s - 1 / (y_s - 1)
    rate_D0 = (p_s * y_s * kernel_D0 + y_s**2 * kernel_D0.diff(y_s)) / delta_s.subs(K_s, 1 + 1 / b_s)
    z_sub = 1 / (y_s - 1)
    assert_eq_zero(rate_D0 - b_s * (1 + z_sub) ** 2 * (a_s - b_s - z_sub))
    emit_domain(
        "proj:neg to proj:J mechanical identities",
        kind="identities",
        domain="y>K>1, m_r>0, a>=10",
        wall="x = r_* y - ((1+K) r_* + e_*)/m_r",
        raw_height_density="y^(a-1)*delta",
    )
    tests += 10

    # L=a^2*b*(x-1/P-r_*(y-K)). On the sloping line the excess
    # over the quadratic in -ab*d/dt(L-J0*(kappa+nu*d)) is a^3*b*(V+d*Lambda).
    d_s, J0_s, kap_s, nu_s = sp.symbols("d J0 kappa nu")
    line_y = K_s - d_s / b_s
    line_x = 1 / P_s + r_star * (line_y - K_s) + J0_s * (kap_s + nu_s * d_s) / (a_s**2 * b_s)
    barrier_dot = a_s**2 * b_s * (dx_s - r_star * dy_s) + J0_s * nu_s * b_s * dy_s
    R0, R1, R2 = _line_quadratic(a_s, b_s, K_s, m_star, r_star, J0_s, A_star, kap_s, nu_s)
    excess = (1 + K_s) * r_star + e_s + m_star * (1 / P_s - r_star * K_s + J0_s / (a_s**2 * b_s))
    lower_e = (1 + K_s) * ((a_s - 1) / P_s**2 + mu_s / p_s) - (gamma_s - mu_s) / (b_s * (a_s - b_s))
    J0_wall = a_s**2 * b_s * (r_star * K_s - ((1 + K_s) * r_star + lower_e) / m_star - 1 / P_s)
    assert_eq_zero(excess.subs(J0_s, J0_wall) - (e_s - lower_e))
    residual = (
        -a_s * b_s * barrier_dot.subs({x_s: line_x, y_s: line_y})
        - J0_s * (R0 + d_s * R1 + d_s**2 * R2)
        - a_s**3 * b_s * (-b_s * R_s.subs(y_s, K_s) + d_s * excess)
    )
    assert_eq_zero(residual)
    emit_domain("proj:shift sloping line", kind="identities", domain="a>=10, K=1+1/b, b>0, d=b*(K-y)>=0",
                checked="wall excess and normal velocity on L=J0*(kappa+nu*d)")
    tests += 2

    # --- Part C: FLINT ordered-substitution tests ---
    ctx = fmpz_mpoly_ctx.get(["a", "b", "u", "z"])
    a, b, u, z = ctx.gens()
    p, P = a + 1, 2 * a - 1
    w_u, v_u = 1 + u, P + (a - 2) * u
    m_num = (2 * a + 1) * v_u - p * P * w_u
    diff_u = (a - u) * (a - 1 - 2 * u)
    jet = ((2 * b + 1) * (v_u**2 - (a - 1) * p * w_u**2) * (a - b) + p * diff_u) * p - (a - b) * m_num * (
        b * p * w_u + (1 + b) * v_u
    )
    jn, jd = a * a * jet, m_num * p * P * w_u * (a - b)

    def check_speed(name, poly_expr, region: str = "", part: str = "", xstep=None, extra_factors=()):
        steps = [] if xstep is None else [xstep]
        if part == "n":
            steps.append((1, 50 * u * (1 + b) + a * b, 50 * (1 + b)))
        else:
            steps.append((1, 5 * u + P * b, 5 * (1 + b)))
        steps.append((2, P * (22 + 21 * u), 154 * (1 + u)))
        if region == "l":
            steps.append((0, 3 + 10 * a, 1 + a))
        elif region == "h":
            steps.append((0, 10 + a, 1))
        else:
            steps.append((0, 3 + a, 1))
        faces = (2, 0) if region == "h" else (2,)
        factors = extra_factors + (a, p, P, b, b - u, 1 + b, 1 + u, a - b, diff_u, m_num)
        label = f"proj:shift_speed_{name}"
        transformed = guard_and_transform_flint(poly_expr, steps, faces, factors, label)
        _assert_positive_flint_faces(transformed, faces, label=label)

    # J0 > 2/3
    check_speed("J0_gt_2_3", 3 * jn - 2 * jd, "h", "n")
    tests += 1

    # Force difference Y_b - Y_{b0} > -3 chi / 4
    def _force_num(B_var):
        c_lin = a + (1 + B_var) * z
        return (
            v_u * (P * w_u - v_u) * (1 + B_var) * (a + z) ** 2 * c_lin
            - (a - 1) * (2 * B_var + 1) * (a + z) * a * p * w_u * w_u * c_lin
            + a**3 * B_var * p * w_u * w_u * c_lin
            + (a - 1 - u - B_var) * (1 + B_var) * (a + z) ** 2 * a * p
        )

    c0_f, c1_f = a + w_u * z, a + (1 + b) * z
    ydiff = c0_f * _force_num(b) - c1_f * _force_num(u)
    assert not (ydiff % (b - u)), "Exact divisibility by (b - b0) failed in force control"
    ydiff //= b - u
    f_force = 4 * a * ydiff + 3 * c0_f * c1_f * p * P**2 * w_u**2
    check_speed("force_diff", f_force, "h", "n", (3, z, 1 + z), (c0_f, c1_f))
    tests += 1

    # Shifted powers for D0 (low & high a), T, and N
    w_p = b - z
    s_p = z * (1 + z)
    H_p = -s_p - (a + 2) * w_p * (1 + z) + (a - 2) * w_p * z
    D_p = (1 + z) ** 2 * (a - b - z) * w_p**3
    T_p = b * (1 + z) ** 2 * w_p**2
    N_p = p * (a - b) * T_p + b * (1 + b) * (1 + z) ** 2 * z * ((p + b) * z - a * b)
    top_p, bot_p = (a - 2) * p * (1 + u) ** 2, 9 * diff_u
    for name, Y_p, denom_p in (("D0", D_p, a - b), ("T", T_p, 1), ("N", N_p, p * (a - b))):
        d_p = w_p * Y_p.derivative(3) + 3 * Y_p
        dd_p = s_p * (w_p * d_p.derivative(3) + 4 * d_p) - H_p * d_p
        val_p = bot_p * Y_p - top_p * denom_p * w_p**3
        f_pow = 3 * val_p * dd_p - 5 * s_p * bot_p * d_p * d_p
        for fac in (w_p, z, 1 + z, b, 1 + b, a, p, a - b):
            while f_pow and not f_pow % fac:
                f_pow //= fac
        step_unit = (3, b * a * (1 + z), a * (1 + z) + 1 + b)
        extra_p = (w_p, z, 1 + z)
        if name == "D0":
            check_speed("power_D0_low_a", f_pow, "l", xstep=step_unit, extra_factors=extra_p)
            upper_cut = 77 * a + 400 * (b - u)
            step_hi = (3, 100 * b * a * a * (1 + z), 100 * a * a * (1 + z) + (1 + b) * upper_cut)
            check_speed("power_D0_high_a", f_pow, "h", xstep=step_hi, extra_factors=extra_p)
            tests += 2
        else:
            check_speed(f"power_{name}", f_pow, xstep=step_unit, extra_factors=extra_p)
            tests += 1

    # --- Part D: Independent tensor-Bernstein closed-cube verification ---
    F3, Xc, Yc, Zc = sympy_field("X,Y,Z", QQ)
    a3 = 10 / Xc
    p3, P3 = a3 + 1, 2 * a3 - 1
    b03 = P3 * (21 + Yc) / 154
    b3 = b03 + (P3 / 7 - b03) * Zc
    K3 = 1 + 1 / b3
    u3 = (P3 + (a3 - 2) * b03) / (P3 * (1 + b03))
    mu3, gamma3 = u3 * (1 - u3), a3 * (a3 - 1) / P3**2
    r3 = -u3 / p3
    m3 = -1 - (2 * a3 + 1) * r3
    assert_positive_bernstein_cube("cube3: a*m_r", a3 * m3)
    elo3 = (1 + K3) * ((a3 - 1) / P3**2 + mu3 / p3) - (gamma3 - mu3) / (b3 * (a3 - b3))
    xlaunch3 = r3 * K3 - ((1 + K3) * r3 + elo3) / m3
    J03 = a3**2 * b3 * (xlaunch3 - 1 / P3)
    A3 = a3 * b3 * (u3 * K3 / p3 - 1 / P3)
    assert_positive_bernstein_cube("cube3: J0 - 2/3", J03 - F3(2) / 3)
    tests += 2

    c0_3 = F3(23) / 30
    chi3 = (b3 - b03) / a3

    # The degree-four Taylor polynomial under the height integral.
    def _height_lower(s_val):
        h_val = hp_val = F3(0)
        q_coeff = F3(1)
        for k_i in range(5):
            h_val += q_coeff * s_val ** (k_i + 2) * (F3(1) / (k_i + 2) + (1 + b3) * s_val / (a3 * (k_i + 3)))
            hp_val += q_coeff * s_val ** (k_i + 1) * (1 + (1 + b3) * s_val / a3)
            q_coeff *= (a3 - 2 - k_i) / (a3 * (k_i + 1))
        return h_val + 4 * chi3 * hp_val

    kappa, nu = F3(13) / 15, F3(1) / 6
    R03, R13, R23 = _line_quadratic(a3, b3, K3, m3, r3, J03, A3, kappa, nu)
    disc_floor = assert_positive_bernstein_cube("cube3: sloping line, negative discriminant", 4 * R03 * R23 - R13**2)
    threshold = c0_3 * (kappa * J03 + 27 * chi3 / 4)
    height_floor = assert_positive_bernstein_cube("cube3: turn below 37/50 + 4 chi", _height_lower(F3(37) / 50) - threshold)
    assert disc_floor == Fraction(443827027, 37949472000) > Fraction(1, 100)
    assert height_floor == Fraction(3729378164394829621, 1650515625000000000000) > Fraction(1, 500)
    assert Fraction(77, 100) - Fraction(37, 50) == Fraction(3, 100)
    tests += 3

    # 4D closed-cube checks for force difference and shifted D0 power
    def _cube4(val, limited: bool):
        Xg, Yg, Zg, Wg = val.numer.ring.gens
        x_q = Xg / 10
        U_q = (2 - x_q) * (21 + Yg) / 154
        B_q = U_q + ((2 - x_q) / 7 - U_q) * Zg
        s_q = (QQ(77, 100) + 4 * (B_q - U_q)) * Wg if limited else Wg
        sub4 = [(Xg, x_q), (Yg, B_q), (Zg, U_q), (Wg, s_q)]
        return val.field(val.numer.compose(sub4)) / val.field(val.denom.compose(sub4))

    F4, x4, B4, U4, s4 = sympy_field("x,B,U,s", QQ)
    a4 = 1 / x4
    b04 = U4 * a4
    p4, P4 = a4 + 1, 2 * a4 - 1
    u4 = (P4 + (a4 - 2) * b04) / (P4 * (1 + b04))
    gamma4, mu4 = a4 * (a4 - 1) / P4**2, u4 * (1 - u4)

    def _bound_force4(b_arg):
        K4 = 1 + 1 / b_arg
        y4 = K4 * (1 + x4 * s4)
        res4 = (a4 - 1 - b04 - b_arg) / (b_arg * P4**2 * (1 + b04) ** 2)
        red4 = mu4 / p4 - gamma4 * (1 + K4) / (a4 * y4) + gamma4 * K4 / ((a4 - 1) * y4**2) + res4 / (y4 - 1)
        return a4**2 * b_arg * K4 * (1 + x4 * s4) ** 2 * red4

    start4 = _bound_force4(b04)
    assert not start4.numer.evaluate(3, 0)
    z04 = b04 / (1 + (x4 + U4) * s4)
    deriv4 = ((1 - x4) * start4 + (1 + x4 * s4) * start4.diff(s4)) / (s4 * (1 + (x4 + U4) * s4))
    assert deriv4 == gamma4 - (gamma4 - mu4) * (1 + z04) ** 2 * (a4 - b04 - z04) / (a4 - b04)
    rho4 = 2 * b04 / P4
    assert not (deriv4 - rho4 * (1 - rho4)).numer.evaluate(3, 0)
    g4 = (_bound_force4(B4 * a4) - start4) / (B4 - U4) + F4(3) / 4
    min_g4 = assert_positive_bernstein_cube("cube4: force difference per chi plus 3/4", _cube4(g4, False))
    assert min_g4 >= Fraction(49, 648)
    tests += 1

    # Shifted D0 power directly in scaled position s on [0, S_b + 1/300]
    z4 = B4 / (x4 * (1 + (x4 + B4) * s4))
    D4 = x4**2 * (1 + z4) ** 2 * (1 - x4 * z4 / (1 - B4))
    d4 = (1 - 2 * x4) * (1 + x4) * (x4 + U4) ** 2 / (9 * (1 - U4) * (1 - x4 - 2 * U4))
    logh4 = 1 / s4 + (x4 + B4) / (1 + (x4 + B4) * s4) + (1 - 2 * x4) / (1 + x4 * s4)
    ds4 = D4.diff(s4)
    pp4 = s4 * (3 * (D4 - d4) * (ds4.diff(s4) - logh4 * ds4) - 5 * ds4**2)
    scaled4 = pp4 * 3 * (1 - U4) * (1 - B4) ** 2 * (1 - x4 - 2 * U4) * (1 + (x4 + B4) * s4) ** 6 / (B4 * (x4 + B4) ** 2)
    assert scaled4.denom == 1
    assert_positive_bernstein_cube("cube4: D0 shifted power", _cube4(scaled4, True))
    face_010 = (Fraction(0), Fraction(2, 7), Fraction(2, 7))
    # On this limiting face the positive scale factor is 320/7^7.
    t = s4
    corner = sum(F4(coeff) * (F4(2)/7)**(j+k) * t**ell
                 for (i,j,k,ell), coeff in scaled4.numer.items() if i == 0)
    assert corner == 320 * (56 + 24*t - 71*t**2 - 67*t**3 - 5*t**4) / 7**7
    assert _eval_rational_exact(scaled4, *face_010, Fraction(7701, 10000)) > 0
    assert _eval_rational_exact(scaled4, *face_010, Fraction(7702, 10000)) < 0
    emit_domain(
        "cube4: limiting D0 power sign flip",
        face="1/a=0, b/a=b0/a=2/7",
        signs="positive at 0.7701, negative at 0.7702",
    )
    tests += 2

    return tests


def main() -> None:
    require_assertions()
    n1 = check_oblique_identities_and_residues()
    n2 = check_valley_slopes()
    n3 = check_shift_low_q()
    n4 = check_shift_high_q_and_height()
    print(
        f"cert_12_oblique.py PASSED: "
        f"identities_and_residues={n1}, valley_slopes={n2}, "
        f"shift_low_q={n3}, shift_high_q_and_height={n4}"
    )


if __name__ == "__main__":
    main()
