"""Exact algebraic and positivity certificates for Section 4 (Cubic comparison surfaces).

Checks the following algebraic parts of Section 4.
  - Moving-section response equations, turn expansions, and matching Jacobian
    (cub:response, cub:affformula, cub:series, cub:initial).
  - Affine-boundary divided-difference positivity L > 0 and N > 0 by three independent
    derivations (SymPy shifted orthant, FLINT speed-ratio polynomials with exact
    coefficient-by-coefficient match, and tensor-Bernstein positivity on (0,1)^3)
    (cub:affinebracket).
  - Pole-boundary univariate rational bounds (cub:polebracket).
  - Velocity-polynomial propagation, the differential identity for the (-2/3)-power
    law and the two moment numerators (cub:velocitypoly, cub:posints).
  - Algebra for endpoint parametrization, closure variations, pole-edge bounds,
    the zero-force boundary and its transport identity
    (cub:surface, cub:mirrorsurface, cub:poleedge, cub:zero, cub:gcz, cub:gcid).
  - Affine excursion formulas, moving-section derivatives, and joint-match second
    derivative coefficient (cub:Hder, cub:constant).

The paper proves the surface transport and comparison arguments.
Zero floating-point arithmetic is used. Assertions must remain enabled (do not run -O).
"""
from __future__ import annotations

import sys
from collections import defaultdict
from math import comb
from pathlib import Path

if not __debug__:
    raise RuntimeError("Certificates require Python assertions enabled (do not pass -O).")

sys.path.insert(0, str(Path(__file__).resolve().parent))

from _kernel import (
    QQ,
    ZZ,
    assert_eq_zero,
    assert_positive_flint,
    emit_domain,
    fmpz_mpoly_ctx,
    require_assertions,
    sp,
    sympy_field,
)
from sympy.polys.rings import ring as sympy_ring


def _flint_vars(names: str):
    return fmpz_mpoly_ctx.get(names.split()).gens()


def _eq_field(a, b) -> None:
    if a != b and a - b:
        raise ArithmeticError(f"Nonzero field difference: {a - b}")


def _bernstein_sign_cube(poly, name: str) -> tuple[int, tuple[int, ...], int]:
    """Unnormalized tensor Bernstein expansion on the open unit cube (0,1)^d."""
    degrees = tuple(int(d) for d in poly.degrees())
    coeffs = dict(poly)
    for axis, deg in enumerate(degrees):
        updated: dict[tuple[int, ...], object] = defaultdict(int)
        for key, val in coeffs.items():
            i = key[axis]
            for j in range(i, deg + 1):
                updated[key[:axis] + (j,) + key[axis + 1 :]] += val * comb(deg - i, j - i)
        coeffs = {k: v for k, v in updated.items() if v}
    if not coeffs or min(coeffs.values()) * max(coeffs.values()) <= 0:
        raise ArithmeticError(f"Indeterminate Bernstein sign for {name}")
    return (1 if min(coeffs.values()) > 0 else -1), degrees, len(coeffs)


def _assert_positive_unit_cube(expr, name: str) -> dict[str, object]:
    """Verify strict positivity on (0,1)^d by checking numerator and denominator share a strict Bernstein sign."""
    num_info = _bernstein_sign_cube(expr.numer, name + " (numer)")
    den_info = _bernstein_sign_cube(expr.denom, name + " (denom)")
    assert num_info[0] == den_info[0], f"Opposite numerator/denominator signs for {name}"
    return {"numerator": num_info, "denominator": den_info}


def _transport_BC(z, E):
    """Derive B(t,z) and C(t,z) from unit-half-width speed weights."""
    p, n = 1 + z, 1 - z
    q = 1 / (E * (p * p - n * n))
    dx = p * n / (p + n)
    B = dx * (1 / p**3 + 1 / (E**2 * n**3)) / q
    C = 3 * dx * (1 / p**5 + 1 / (E**4 * n**5)) / q**2
    return B, C


def check_moving_section_and_series() -> None:
    """Verify cub:response, cub:affformula, cub:series, cub:initial, and the 7th-order term in cub:mirror."""
    require_assertions()

    # Part 1: Moving-section evolution equations and affine G, P formulas
    _, p, n, E, W, a, b = sympy_field("p,n,E,W,a,b", QQ)
    V = p + n
    z = (p - n) / V
    q = 1 / (E * (p * p - n * n))
    F, H = -p - W, n - W

    def dy(expr):
        return (
            expr.diff(p) / p
            + expr.diff(n) / (n * E**2)
            + expr.diff(E) * E * a / 2
            + expr.diff(a) * b
        )

    tx = -(dy(H) * E**2 - dy(F))
    ax = dy(tx) - dy(F) * a
    bx = dy(ax) - dy(F) * b

    def dot(expr):
        return (
            expr.diff(p) * F / p
            + expr.diff(n) * H / n
            + expr.diff(E) * E * tx / 2
            + expr.diff(a) * ax
            + expr.diff(b) * bx
        ) / tx

    T = a / q
    G = (b + a * a / 2) / q**2
    B, C = _transport_BC(z, E)

    _eq_field(tx, -1 / p - 1 / n)
    _eq_field(dot(V), W)
    _eq_field(dot(z), (1 - z * z) / 2 - 2 * z * W / V)
    _eq_field(dot(T), T / (2 * z) - B)
    _eq_field(dot(G), G / z + C)
    _eq_field(dy(q) / q, -q * (T / 2 + 2 * (E - 1 / E)))

    # Affine relation: T_y = t_y * dot(T) solves for b and recovers G_a.
    h_aff = dy(T) - a * dot(T)
    _eq_field(G - h_aff / (q * q * h_aff.diff(b)), T * (T / (2 * z) - B - 2 * (E - 1 / E)))

    # Equivalent rational forms of B, C in z and u = (1+z)/(1-z), plus affine P formula.
    _, z2, E2, T2, s2 = sympy_field("z,E,T,s", QQ)
    B2, C2 = _transport_BC(z2, E2)
    _eq_field(B2, 2 * z2 * (E2 * (1 - z2) / (1 + z2) ** 2 + (1 + z2) / (E2 * (1 - z2) ** 2)))
    _eq_field(C2, 24 * z2 * z2 * (E2**2 * (1 - z2) / (1 + z2) ** 4 + (1 + z2) / (E2**2 * (1 - z2) ** 4)))
    u2 = (1 + z2) / (1 - z2)
    _eq_field(B2, (u2 - 1) * (E2 / u2**2 + u2 / E2))
    _eq_field(C2, 3 * (u2 - 1) ** 2 * (u2 + 1) * (E2**2 / u2**4 + u2 / E2**2))
    J2 = B2 + 2 * (E2 - 1 / E2)
    G2 = T2 * (T2 / (2 * z2) - J2)
    _eq_field((G2.diff(z2) + s2 * G2.diff(T2)) / s2, T2 / z2 - J2 - T2 * (B2.diff(z2) + T2 / (2 * z2 * z2)) / s2)

    emit_domain(
        "cub:response,cub:affformula",
        domain="p>n>0, t>0, E=exp(t/2), z=(p-n)/(p+n); T_{a,z} != 0 for P",
        identities=["tx", "dot(V)", "dot(z)", "dot(T)", "dot(G)", "log(Q)_y", "G_a", "P_a", "B(u)", "C(u)"],
    )

    # Part 2: Exact formal turn series (cub:series, cub:initial, cub:mirror Step 4)
    R, A, B_coeff, C_coeff = sympy_ring("A,B,C", QQ)

    def mul_series(*args):
        acc = {0: R.one}
        for factor_arg in args:
            if not isinstance(factor_arg, dict) or isinstance(factor_arg, type(A)):
                factor_arg = {0: factor_arg}
            out = defaultdict(lambda: R.zero)
            for i, f_val in acc.items():
                for j, g_val in factor_arg.items():
                    if i + j <= 10:
                        out[i + j] += f_val * g_val
            acc = dict(out)
        return acc

    def add_series(*args):
        acc = defaultdict(lambda: R.zero)
        for s_arg in args:
            for i, val in s_arg.items():
                acc[i] += val
        return acc

    def inv_series(g):
        _eq_field(g[0], R.one)
        out = {0: R.one}
        for i in range(1, 11):
            out[i] = -sum((g.get(j, R.zero) * out[i - j] for j in range(1, i + 1)), R.zero)
        return out

    def exp_series(g):
        out = {0: R.one}
        for i in range(1, 11):
            out[i] = sum((j * g.get(j, R.zero) * out[i - j] for j in range(1, i + 1)), R.zero) / i
        return out

    def d_turn(g):
        # W(h) * d/dh at fixed section with u = sqrt(2(h-x)/W(h)), A=W', B=W*W'', C=W^2*W'''.
        res = defaultdict(lambda: R.zero)
        for deg_n, coeff in g.items():
            res[deg_n - 2] += deg_n * coeff
            res[deg_n] += (
                B_coeff * coeff.diff(A)
                + (A * B_coeff + C_coeff) * coeff.diff(B_coeff)
                + 2 * A * C_coeff * coeff.diff(C_coeff)
                - deg_n * A * coeff / 2
            )
        return res

    W_ser = {2: -A / 2, 4: B_coeff / 8, 6: -C_coeff / 48}
    F_ser = {0: R.one}
    for i in range(1, 9):
        F_ser[i] = (F_ser[i - 1] + W_ser.get(i, R.zero)) / (i + 2)
        F_ser[i] -= sum((F_ser[k] * F_ser[i - k] for k in range(1, i)), R.zero) / 2
    Fm_ser = {deg_n: (-1) ** deg_n * val for deg_n, val in F_ser.items()}

    flight = inv_series(F_ser)
    t_ser = {i + 1: 2 * val / (i + 1) for i, val in flight.items() if i % 2 == 0}
    z_ser = mul_series(
        {deg_n: val for deg_n, val in F_ser.items() if deg_n % 2 == 1},
        inv_series({deg_n: val for deg_n, val in F_ser.items() if deg_n % 2 == 0}),
    )

    y_ser = mul_series({2: R.one / 2}, F_ser, F_ser)
    ym_ser = mul_series({2: R.one / 2}, Fm_ser, Fm_ser)
    dy_ser = {i: v for i, v in add_series(d_turn(y_ser), mul_series(2 * A, y_ser)).items() if v}
    ty_ser = mul_series(d_turn(t_ser), inv_series(dy_ser))
    tyy_ser = mul_series(add_series(d_turn(ty_ser), mul_series(-2 * A, ty_ser)), inv_series(dy_ser))
    qi_ser = mul_series(2, add_series(y_ser, mul_series(-1, ym_ser)), exp_series(mul_series(R.one / 2, t_ser)))
    T_ser = mul_series(ty_ser, qi_ser)
    G_ser = mul_series(add_series(tyy_ser, mul_series(R.one / 2, ty_ser, ty_ser)), qi_ser, qi_ser)

    def revert_t(series_dict, order: int):
        cur = dict(series_dict)
        if any(val and i < 0 for i, val in cur.items()):
            raise ArithmeticError("Unremoved pole in series reversion")
        coeffs_out = []
        for i in range(order + 1):
            c_i = cur.get(i, R.zero) / 2**i
            coeffs_out.append(c_i)
            cur = add_series(cur, mul_series(-c_i, *([t_ser] * i)))
        return coeffs_out

    Z_c = revert_t(z_ser, 7)
    T_c = revert_t(T_ser, 7)
    G_c = revert_t(G_ser, 6)

    _eq_field(Z_c[1] * 6, R.one)
    _eq_field(Z_c[3] * 360, 2 * A - 1)
    _eq_field(Z_c[5] * 30240, 6 * A**2 - 8 * A + 2 - 9 * B_coeff)
    _eq_field(T_c[2] * 3, 2 * R.one)
    _eq_field(T_c[4] * 540, 19 - 48 * A)
    _eq_field(T_c[6] * 544320, 1440 * A**2 - 1248 * A + 277 + 864 * B_coeff)
    _eq_field(G_c[3] * 9, -4 * R.one)
    _eq_field(G_c[5] * 135, -2 * (12 * A - 1))
    for zero_term in [*Z_c[::2], *T_c[1::2], *G_c[::2], T_c[0], G_c[1]]:
        _eq_field(zero_term, R.zero)

    # Matching data of cub:initial and seventh-degree W''' coefficient of cub:mirror Step 4
    _eq_field((T_c[2] + 16 * Z_c[1]) * 3, 10 * R.one)
    _eq_field((T_c[4] + 16 * Z_c[3]) * 108, -R.one)
    _eq_field(Z_c[3].diff(A) * 180, R.one)
    _eq_field((T_c[6] + 16 * Z_c[5]).diff(B_coeff) * 315, -R.one)
    _eq_field(Z_c[7].diff(C_coeff) * (128 * 12 * 7 * 9), R.one)

    emit_domain(
        "cub:series,cub:initial",
        domain="Analytic ordinary turn with W(h)>0; arbitrary real A=W', B=W*W'', C=W^2*W'''",
        jacobian_diagonal=["1/180", "-1/315"],
        z7_W3_coeff="1/(128*12*7*9)",
    )
    print("check_moving_section_and_series: OK")


def _positive_shifted_sympy(expr, scale, variables, shifts, expected_count: int, label: str) -> dict:
    scale_poly = sp.Poly(scale, *variables, domain=ZZ).shift_list(shifts)
    assert scale_poly.coeffs() and min(scale_poly.coeffs()) > 0, f"Non-positive multiplier for {label}"
    poly = sp.Poly(sp.cancel(expr * scale), *variables, domain=ZZ).shift_list(shifts)
    assert len(poly.terms()) == expected_count, f"Expected {expected_count} terms, got {len(poly.terms())}"
    assert all(c > 0 for c in poly.coeffs()), f"Non-positive coefficient in {label}"
    emit_domain(
        label,
        variables=[str(v) for v in variables],
        positive_shifts=shifts,
        zero_allowed=[],
        positive_multiplier=str(scale),
        terms=expected_count,
    )
    return poly.as_dict()


def check_affine_boundary() -> None:
    """Certify L > 0 and N > 0 in cub:affinebracket via three independent exact methods."""
    require_assertions()

    # Method 1: SymPy shifted positive-orthant polynomials (102 and 133 strictly positive terms)
    u, w, f, j = sp.symbols("u w f j")
    z, v = (u - 1) / (u + 1), (w - 1) / (w + 1)
    E = f * u
    M = 1 / E

    def B_fn(x):
        return 2 * x * (E * (1 - x) / (1 + x) ** 2 + M * (1 + x) / (1 - x) ** 2)

    def C_fn(x):
        return 24 * x**2 * (E**2 * (1 - x) / (1 + x) ** 4 + M**2 * (1 + x) / (1 - x) ** 4)

    assert_eq_zero(B_fn(z) - E * (u - 1) / u**2 - u * (u - 1) / E)
    assert_eq_zero(C_fn(z) - 3 * (u - 1) ** 2 * (u + 1) * (E**2 / u**4 + u / E**2))

    J = sp.factor(B_fn(z) + 2 * (E - M))
    D = sp.factor((E * (1 - z) - M * (1 + z)) / 2)
    b1 = sp.factor(1 - (1 + z) * (1 - 1 / f) / 2)
    T1 = sp.factor(8 * z * (D - z * b1) / (1 - z**2))
    dB = sp.factor((B_fn(v) - B_fn(z)) / (v - z))
    dC = sp.factor((C_fn(v) - C_fn(z)) / (v - z))
    H = sp.factor(J / 2 + v * dB)
    K = z * v * (dC - J * dB)
    L_expr = K + T1 * H - 3 * (f - 1) * (u - 1) ** 3 / (f * u)
    sympy_L = _positive_shifted_sympy(L_expr, 2 * f**2 * u**2 * w**4, (u, w, f), [1, 1, 1], 102, "cub:affinebracket:L")

    b_var = (b1 + j) / (1 + j)
    T_var = 8 * z * (D - z * b_var) / (1 - z**2)
    Bz = sp.factor((sp.diff(B_fn(v), w) / sp.diff(v, w)).subs(w, u))
    A = Bz + T_var / (2 * z**2)
    W0 = z * b_var * (1 - z**2) * ((E + M) / 2 + b_var) - (1 + z**2) * (b_var * D - z)
    N_expr = (1 - z**2) ** 2 * A * (b_var * D - z) - 8 * (b_var - b1) * W0
    sympy_N = _positive_shifted_sympy(
        N_expr, f**3 * (u - 1) * (u + 1) ** 6 * (1 + j) ** 3, (u, j, f), [1, 0, 1], 133, "cub:affinebracket:N"
    )

    # Method 2: Independent python-flint integer polynomial derivation via divided differences in speed ratios
    i_f, j_f, k_f = _flint_vars("i j k")
    u_f, w_f, f_f = 1 + i_f, 1 + j_f, 1 + k_f
    q1, q2, q3 = u_f + w_f, u_f * u_f + u_f * w_f + w_f * w_f, (u_f + w_f) * (u_f * u_f + w_f * w_f)
    beta = f_f * f_f * (q1 - u_f * w_f) + w_f * w_f * (q1 - 1)
    chi = 3 * (f_f**4 * (-(u_f * w_f) ** 3 + q1 * (u_f * w_f) ** 2 + q2 * u_f * w_f - q3) + w_f**4 * (q3 - q2 - q1 + 1))
    J_f = f_f * f_f * (2 * u_f - 1) + u_f - 2
    D1_f = (u_f + 1) * (f_f * f_f * u_f - 1) - i_f * (f_f + u_f)
    flint_L = i_f * (j_f * (chi - (u_f + 1) * w_f * w_f * J_f * beta) + 2 * D1_f * w_f * w_f * (w_f * w_f * J_f + j_f * beta) - 6 * f_f * u_f * w_f**4 * k_f * i_f * i_f)
    assert assert_positive_flint(flint_L) == 102

    P_f, R_f, r_f = (u_f + 1) * (1 + j_f), f_f + u_f + f_f * (u_f + 1) * j_f, j_f * u_f * k_f
    C0_f = R_f * (f_f * f_f * u_f - 1) - i_f * P_f * f_f * f_f
    D0_f = P_f * (f_f * f_f * u_f - 1) - i_f * R_f
    beta0_f = f_f * f_f * (2 - u_f) + u_f * (2 * u_f - 1)
    W0_f = i_f * R_f * (P_f * (f_f * f_f * u_f * u_f + 1) + 2 * u_f * R_f) - (u_f * u_f + 1) * P_f * C0_f
    flint_N = 8 * (P_f * C0_f * (i_f * P_f * beta0_f + 2 * u_f * D0_f) - 2 * i_f * r_f * W0_f)
    assert assert_positive_flint(flint_N) == 133

    # Exact coefficient-by-coefficient equality between SymPy and FLINT derivations
    assert {k: int(v) for k, v in sympy_L.items()} == {k: int(v) for k, v in flint_L.to_dict().items()}, (
        "SymPy and FLINT L polynomials differ"
    )
    assert {k: int(v) for k, v in sympy_N.items()} == {k: int(v) for k, v in flint_N.to_dict().items()}, (
        "SymPy and FLINT N polynomials differ"
    )

    emit_domain(
        "cub:affinebracket:flint_match",
        domain="i,j,k>0 after unit shifts (u=1+i, w=1+j or j>0, f=1+k)",
        terms=[102, 133],
        exact_dict_match=True,
    )

    # Method 3: Independent tensor-Bernstein verification on the open unit cube (z, v, k) in (0,1)^3
    R_c, z_c, v_c, k_c = sympy_field("z,v,k", QQ)
    E_c = (1 + z_c) / (k_c * (1 - z_c))
    B_c, C_c = _transport_BC(z_c, E_c)
    BV_c, CV_c = _transport_BC(v_c, E_c)
    dB_c, dC_c = (BV_c - B_c) / (v_c - z_c), (CV_c - C_c) / (v_c - z_c)
    _assert_positive_unit_cube(R_c(dB_c.denom) ** 2, "[B] denominator nonzero on diagonal")
    _assert_positive_unit_cube(R_c(dC_c.denom) ** 2, "[C] denominator nonzero on diagonal")

    J_c = B_c + 2 * (E_c - 1 / E_c)
    D_c = (E_c * (1 - z_c) - (1 + z_c) / E_c) / 2
    b1_c = 1 - (1 + z_c) * (1 - k_c) / 2

    def tt_c(b_val):
        return 8 * z_c * (D_c - z_c * b_val) / (1 - z_c * z_c)

    T1_c, T0_c = tt_c(b1_c), tt_c(1)
    G1_c = T1_c * (T1_c / (2 * z_c) - J_c)
    lower_c = z_c * v_c * (dC_c + (T1_c / z_c - J_c) * dB_c) - G1_c + (T1_c / z_c - J_c) * T1_c / 2
    err_c = 12 * z_c / (1 - z_c * z_c)
    u_c, f_c = (1 + z_c) / (1 - z_c), 1 / k_c
    L_c = z_c * v_c * (dC_c - J_c * dB_c) + T1_c * (J_c / 2 + v_c * dB_c) - 3 * (f_c - 1) * (u_c - 1) ** 3 / (f_c * u_c)
    _eq_field(lower_c - (T1_c - T0_c) * err_c / 2, L_c)
    info_err = _assert_positive_unit_cube(T0_c / z_c - J_c + err_c, "T0/z - J + 12z/(1-z^2)")
    info_L = _assert_positive_unit_cube(L_c, "L on open unit cube")

    b_c = b1_c + (1 - b1_c) * v_c
    t_c = tt_c(b_c)
    A_c = B_c.diff(z_c) + B_c.diff(k_c) * 2 * k_c / (1 - z_c * z_c) + t_c / (2 * z_c * z_c)
    d_c = D_c - z_c * b_c
    _assert_positive_unit_cube(b_c * D_c - z_c, "bD - z")
    _assert_positive_unit_cube(d_c, "d = D - zb")
    bound_c = 8 * z_c * ((E_c + 1 / E_c) / 2 + b_c) * b_c * d_c / ((1 - z_c * z_c) * (b_c * D_c - z_c)) - 8 * (1 + z_c * z_c) * d_c / (1 - z_c * z_c) ** 2
    W0_c = z_c * b_c * (1 - z_c * z_c) * ((E_c + 1 / E_c) / 2 + b_c) - (1 + z_c * z_c) * (b_c * D_c - z_c)
    _eq_field(bound_c, 8 * d_c * W0_c / ((1 - z_c * z_c) ** 2 * (b_c * D_c - z_c)))
    N_c = (1 - z_c * z_c) ** 2 * A_c * (b_c * D_c - z_c) - 8 * (b_c - b1_c) * W0_c
    mult_c = 8 * z_c * d_c / ((1 - z_c * z_c) ** 3 * (b_c * D_c - z_c))
    corr_c = t_c * A_c - (T1_c - t_c) * bound_c / z_c
    _eq_field(corr_c, mult_c * N_c)
    _assert_positive_unit_cube(mult_c, "affine correction multiplier")
    info_N = _assert_positive_unit_cube(corr_c, "N correction on open unit cube")

    emit_domain(
        "cub:affinebracket:bernstein",
        domain="(z,v,k) in (0,1)^3 with k=exp(-t/2)(1+z)/(1-z)",
        err_bound=info_err,
        L_cube=info_L,
        N_cube=info_N,
    )
    print("check_affine_boundary: OK (102 and 133 positive terms, 3-way verified)")


def check_pole_boundary() -> None:
    """Certify the univariate rational bounds in cub:polebracket."""
    require_assertions()

    R_p, z = sympy_field("z", QQ)
    b_pos = 2 * z * (1 - z) / (1 + z) ** 2
    c_pos = 24 * z**2 * (1 - z) / (1 + z) ** 4

    # Exact derivatives of the positive-exponential parts
    _eq_field(b_pos.diff(z), 2 * (1 - 3 * z) / (1 + z) ** 3)
    _eq_field(c_pos.diff(z), 24 * z * (z**2 - 5 * z + 2) / (1 + z) ** 5)

    # Lower bounds -1/2 and -3/2 on (0,1)
    _assert_positive_unit_cube(2 * b_pos.diff(z) + 1, "B_+ derivative > -1/2 on (0,1)")
    _assert_positive_unit_cube(2 * c_pos.diff(z) + 3, "C_+ derivative > -3/2 on (0,1)")

    # Nonnegativity on (0, 1/3)
    v = z / 3
    _assert_positive_unit_cube((2 * v * (1 - v) / (1 + v) ** 2).diff(z), "B_+ derivative > 0 on (0,1/3)")
    _assert_positive_unit_cube((24 * v * v * (1 - v) / (1 + v) ** 4).diff(z), "C_+ derivative > 0 on (0,1/3)")

    # Bounds on (1/3, 1)
    u = (1 + 2 * z) / 3
    _assert_positive_unit_cube(8 * u - (1 + u) ** 3, "8z_* > (1+z_*)^3 on (1/3,1)")
    _assert_positive_unit_cube((1 + u) ** 3 / (1 - u) ** 2 - R_p(16) / 3, "(1+z)^3/(1-z)^2 > 16/3 on (1/3,1)")

    emit_domain(
        "cub:polebracket",
        domain="z in (0,1), split at z=1/3",
        checks=["b'_+ > -1/2", "c'_+ > -3/2", "b'_+ > 0 on (0,1/3)", "c'_+ > 0 on (0,1/3)", "8z > (1+z)^3 on (1/3,1)", "(1+z)^3/(1-z)^2 > 16/3 on (1/3,1)"],
    )
    print("check_pole_boundary: OK")


def check_velocity_polynomial_and_moments() -> None:
    """Check cub:velocitypoly identities and positivity of the paired numerators in cub:posints."""
    require_assertions()

    # Part 1: Velocity-polynomial propagation (cub:prop, cub:prop2, cub:velocitypoly)
    R_v, A, B, C, D, v = sympy_field("A,B,C,D,v", QQ)
    f_poly = A + B * v + C * v * v + D * v**3
    W = A / B
    da, db, dc = 2 * C * W, C + 3 * D * W, 2 * D

    def dx(expr):
        return expr.diff(A) * da + expr.diff(B) * db + expr.diff(C) * dc

    _eq_field(v * dx(f_poly) - (v + W) * f_poly.diff(v), -f_poly)
    J = A / B**2
    _eq_field(dx(W), J * (C - 3 * D * W))
    _eq_field(dx(1 / J), 6 * D)
    shift = R_v(2) / 9 - dx(W)
    _eq_field(dx(shift), -9 * D * J * shift)
    _eq_field(3 * shift * dx(dx(shift)), 5 * dx(shift) ** 2)
    _eq_field(dx(v / f_poly), ((v + W) / f_poly).diff(v))
    _eq_field(shift, 3 * W**2 * (D - B * C / (3 * A) + 2 * B**3 / (27 * A**2)) / B)
    # Reparametrization by a_1 = B at a positive pole (a_1 = 0, a_0 a_3 > 0)
    _eq_field(1 / db, B / (B * C + 3 * D * A))
    _eq_field(da / db, 2 * C * A / (B * C + 3 * D * A))

    emit_domain(
        "cub:velocitypoly",
        domain="a0>0, a1 nonzero, a3>=0; at positive pole a1=0, a0*a3>0 reparametrized by a1",
        identities=["vf_w=(v+W)f_v-f", "W'", "(1/J)'=6a3", "W''=9a3*J*(2/9-W')", "affine (-2/3)-power", "closure conservation", "c-W' sign"],
    )

    # Part 2A. FLINT verification of the two moment numerator identities (cub:posints).
    Y_f, a_f, b_f, r_f = _flint_vars("Y a b r")
    X_f, Z_f = (1 + Y_f) * (Y_f + a_f) ** 2, b_f * b_f * (Y_f - r_f) ** 2
    K_f = X_f - Z_f

    def D_op(g):
        return (2 * (1 + Y_f) * g.derivative(0) + g) * K_f - 2 * (1 + Y_f) * g * K_f.derivative(0)

    n_f = 2 * (1 + Y_f) * Y_f * (Y_f + a_f) * (Y_f - r_f)
    num1_f = (2 + 3 * r_f) * (Y_f * Y_f * (X_f + Z_f) + D_op(Y_f * Y_f)) - 4 * a_f * n_f
    num2_f = (2 + 3 * r_f) * Y_f * (X_f + Z_f) - 2 * n_f + 2 * (Y_f - r_f) * K_f + r_f * D_op(Y_f)
    assert num1_f == 4 * Y_f * (1 + Y_f) * (a_f * (a_f + Y_f) * (3 * r_f * Y_f + 5 * r_f + 2) + b_f * b_f * r_f * (Y_f - r_f) * (3 * r_f + 2))
    assert num2_f == 4 * Y_f * (1 + Y_f) * (a_f * (a_f + Y_f) * (r_f + 1) + b_f * b_f * r_f * (Y_f - r_f))

    # Part 2B: Independent SymPy derivation from paired reciprocal tails + orthant positivity
    R_m, U_m, a_m, b_m, r_m = sympy_field("U,a,b,r", QQ)
    Y_m = U_m * U_m - 1
    Pp = U_m * (Y_m + a_m) - b_m * (Y_m - r_m)
    Pm = -U_m * (Y_m + a_m) - b_m * (Y_m - r_m)
    K_m = -Pp * Pm
    paired = (1 / Pp + 1 / Pm) / 2
    _eq_field(paired, b_m * (Y_m - r_m) / K_m)
    N_m = a_m * paired.diff(a_m) + b_m * paired.diff(b_m) + paired
    I_m = paired.diff(b_m) - paired.diff(r_m) * r_m / b_m
    _eq_field(N_m, U_m * Y_m * (1 / Pp**2 - 1 / Pm**2) / 2)
    _eq_field(I_m, Y_m * (1 / Pp**2 + 1 / Pm**2) / 2)

    d1_m = (2 + 3 * r_m) * Y_m * I_m - 4 * a_m * N_m / b_m + (2 + 3 * r_m) * (U_m * Y_m * Y_m / K_m).diff(U_m)
    d2_m = (2 + 3 * r_m) * I_m - 2 * N_m / b_m + 2 * paired / b_m + r_m * (U_m * Y_m / K_m).diff(U_m)
    _eq_field(d1_m * K_m**2, 4 * Y_m * (1 + Y_m) * (a_m * (a_m + Y_m) * (3 * r_m * Y_m + 5 * r_m + 2) + b_m * b_m * r_m * (Y_m - r_m) * (3 * r_m + 2)))
    _eq_field(d2_m * K_m**2, 4 * Y_m * (1 + Y_m) * (a_m * (a_m + Y_m) * (r_m + 1) + b_m * b_m * r_m * (Y_m - r_m)))

    supports = []
    X_g, A_g, B_g, R_g = R_m.ring.gens
    for diff_m in (d1_m, d2_m):
        cleared = diff_m * K_m**2
        _eq_field(cleared.denom, R_m.ring.one)
        shifted = cleared.numer.compose({X_g: X_g + 1, A_g: A_g + B_g * R_g})
        assert shifted and min(shifted.values()) > 0, "Non-positive moment numerator"
        supports.append(len(shifted))

    emit_domain(
        "cub:posints",
        domain="U=1+x>1, a=b*r+y>b*r, b>0, r>0, K>0 (cleared by K^2>0)",
        moment_supports=supports,
    )
    print(f"check_velocity_polynomial_and_moments: OK (supports={supports})")


def _jets(x):
    """(v, dv/dy, d^2v/dy^2) and (1/v, d(1/v)/dy, d^2(1/v)/dy^2) at energy y=v^2/2."""
    return (x, 1 / x, -1 / x**3), (1 / x, -1 / x**3, 3 / x**5)


def _jet_prod(*terms):
    a, b, c = 1, 0, 0
    for u, v, w in terms:
        a, b, c = a * u, b * u + a * v, c * u + 2 * b * v + a * w
    return a, b, c


def _jet_poly(v_jet, coeffs):
    p, q, r = 0, 0, 0
    for c in reversed(coeffs):
        p, q, r = _jet_prod((p, q, r), v_jet)
        p += c
    return p, q, r


def _implicit_response(f_jet_fn, p, n):
    """Compute (T, G) by implicit differentiation of closure at fixed f with p^2-n^2=1."""
    E, ep, epp = f_jet_fn(p)
    M, mp, mpp = f_jet_fn(-n)
    m1 = M / E
    t1 = ep / E - mp * m1 / M
    m2 = -m1 * t1
    t2 = epp / E - (ep / E) ** 2 - (mpp * m1**2 + mp * m2) / M + (mp * m1 / M) ** 2
    return E * t1, E**2 * (t2 + t1 * t1 / 2)


def check_surface_endpoints_and_boundaries() -> None:
    """Check the endpoint and variation algebra in cub:end through cub:partials,
    the pole-edge identities and the zero-force formulas cub:zero, cub:gcz and cub:gcid.
    """
    require_assertions()

    # Part 1A: FLINT polynomial identities in scaled velocity dv
    z_f, a_f, b0_f, r_f = _flint_vars("z a b r")
    u_f, w_f = 1 - z_f, 1 + z_f
    J_f = u_f * w_f
    for is_pole, b_f in ((False, b0_f), (True, 3 * z_f)):
        c1 = 3 * z_f - b_f
        c2 = 3 * z_f * z_f - 2 * b_f * z_f + a_f - 1
        c3 = z_f**3 - b_f * z_f * z_f + (a_f - 1) * z_f + b_f * (1 + r_f)
        Ep, Em = a_f + b_f * r_f, a_f - b_f * r_f
        assert u_f**3 + c1 * u_f**2 + c2 * u_f + c3 == Ep
        assert w_f**3 - c1 * w_f**2 + c2 * w_f - c3 == Em
        assert 27 * c3 - 9 * c1 * c2 + 2 * c1**3 == b_f * (9 * (a_f + 2) + 27 * r_f - 2 * b_f * b_f)
        Dp = J_f * (c1 * u_f + 2 * c2) + 3 * c3 * w_f
        Dm = J_f * (-c1 * w_f + 2 * c2) - 3 * c3 * u_f
        T_f = Dp - Dm
        assert T_f == 2 * (3 * (a_f * z_f + b_f * r_f) + 2 * b_f * J_f)

        def S_monomial(j_deg: int):
            sign = -1 if j_deg % 2 else 1
            return j_deg * (j_deg - 2) * (w_f * w_f * u_f ** (3 - j_deg) * Ep - sign * u_f * u_f * w_f ** (3 - j_deg) * Em) - j_deg * w_f * u_f ** (3 - j_deg) * T_f

        assert J_f**2 * S_monomial(3) - 4 * z_f * J_f * S_monomial(2) + (4 * z_f * z_f - 2 * J_f) * S_monomial(1) + S_monomial(-1) == 16 * a_f * J_f**2
        assert z_f * J_f * S_monomial(3) + (J_f - 2 * z_f * z_f) * S_monomial(2) - 3 * z_f * S_monomial(1) == -4 * J_f**2 * b_f * (2 + 3 * r_f)
        assert J_f * S_monomial(3) - 2 * z_f * S_monomial(2) - S_monomial(1) - 4 * J_f * Dm == 8 * J_f**2
        if is_pole:
            G_f = 6 * c3 * (Ep * w_f * w_f + Em * u_f * u_f) - Dp * Dp + Dm * Dm
            delta_f = Ep * w_f * w_f - Em * u_f * u_f
            assert 3 * z_f * G_f == T_f * (T_f - 3 * delta_f)
            assert 48 * z_f * J_f - 4 * T_f + 12 * delta_f - 3 * z_f * Ep * w_f**3 == 3 * u_f * z_f * (
                a_f * (z_f * z_f + 4 * z_f + 7) + 3 * r_f * z_f * (z_f * z_f + 4 * z_f - 1)
            )

    # Zero-force polynomial in scaled velocity dv
    E0_f, M0_f = a_f * u_f + b0_f, a_f * w_f - b0_f
    Dp0, Dm0 = 2 * a_f * J_f + 3 * b0_f * w_f, 2 * a_f * J_f - 3 * b0_f * u_f
    assert Dp0 - Dm0 == 3 * (E0_f * w_f - M0_f * u_f)
    G0_f = 6 * b0_f * (E0_f * w_f * w_f + M0_f * u_f * u_f) - Dp0 * Dp0 + Dm0 * Dm0
    assert G0_f == -3 * ((E0_f * w_f) ** 2 - (M0_f * u_f) ** 2)

    # Zero-force z-derivative and transport equation in FLINT
    zz_f, EE_f, MM_f = _flint_vars("z E M")
    uu_f, ww_f = 1 - zz_f, 1 + zz_f
    JJ_f = uu_f * ww_f
    GG_f = -24 * zz_f * zz_f * (EE_f * EE_f * uu_f**4 - MM_f * MM_f * ww_f**4)
    CC_f = 24 * zz_f * zz_f * (EE_f * EE_f * uu_f**5 + MM_f * MM_f * ww_f**5)
    GGz_f = JJ_f * GG_f.derivative(0) + 8 * zz_f * GG_f
    assert GGz_f == 48 * zz_f * (MM_f * MM_f * ww_f**6 - EE_f * EE_f * uu_f**6)
    GGt2_f = EE_f * GG_f.derivative(1) - MM_f * GG_f.derivative(2)
    assert zz_f * (GGt2_f + GGz_f) == 2 * (GG_f + zz_f * CC_f)

    # Part 1B: Independent SymPy verification in physical velocities p, n
    _, k, a, b, r = sympy_field("k,a,b,r", QQ)
    z = k**2
    p, n = (1 + z) / (2 * k), (1 - z) / (2 * k)
    d = (p + n) / (2 * p * n)
    e = (p - n) / (2 * p * n)
    for is_pole in (False, True):
        B_p = 3 * z if is_pole else b
        C_coeffs = [B_p * (1 + r), a - 1, -B_p, 1]

        def f_jet(x):
            v_j, iv_j = _jets(x)
            U_j = ((iv_j[0] + e) / d, iv_j[1] / d, iv_j[2] / d)
            return tuple(d**3 * y_val for y_val in _jet_prod(v_j, v_j, v_j, _jet_poly(U_j, C_coeffs)))

        E_v, DP, _ = f_jet(p)
        M_v, DM, _ = f_jet(-n)
        _eq_field(E_v, (a + B_p * r) / (1 - z) ** 3)
        _eq_field(M_v, (a - B_p * r) / (1 + z) ** 3)
        T_v, G_v = _implicit_response(f_jet, p, n)
        _eq_field(T_v, 8 * z * (3 * (B_p * r + a * z) + 2 * B_p * (1 - z * z)) / (1 - z * z) ** 3)
        if is_pole:
            _eq_field(G_v, T_v * (T_v / (6 * z) - 2 * (E_v / (1 + z) - M_v / (1 - z))))
            gate = (4 * d * d - 2 * G_v / T_v - z * E_v) * (1 - z) ** 2 * (1 + z) ** 3 / z
            _eq_field(gate, (a - 3 * z * r) * (z * z + 4 * z + 7) + 3 * z * r * (2 * z * z + 8 * z + 6))
            break

        def basis(x):
            u_j, v_j, w_j = _jets(x)[0]
            m_j = _jet_prod((u_j - p, v_j, w_j), (u_j + n, v_j, w_j))
            return [_jet_prod(m_j, m_j, _jets(x)[1]), _jet_prod(m_j, (u_j + 1 / e, v_j, w_j)), _jet_prod(m_j, (u_j, v_j, w_j))]

        variations = []
        for upper, lower in zip(basis(p), basis(-n)):
            _eq_field(upper[0], 0)
            _eq_field(lower[0], 0)
            variations.append((upper[1] - lower[1], E_v * upper[2] - M_v * lower[2] - DP * upper[1] + DM * lower[1]))
        _eq_field(variations[0][0], 0)
        _eq_field(variations[1][0], 0)
        _eq_field(variations[2][0], 2 * (p + n))
        _eq_field(variations[0][1], 8 * p * n * (p + n) * d**4 * a)
        _eq_field(variations[1][1], -2 * (p + n) * d * d * b * (2 + 3 * r) / z)
        _eq_field(variations[2][1], 4 * (p + n) * d * d)

        a1 = d * (3 * z - b)
        L0, L1, L2 = (row[1] for row in variations)
        for ratio in (0, 1):
            _eq_field(a1 * L0 / (p * n) ** 2 + a1 * z * d * d * ratio * L1 / (p * n), 2 * (p + n) * d**4 * a1 * (4 * a - b * (2 + 3 * r) * ratio) / (p * n))
            _eq_field((L2 - z * ratio * L1) / (2 * (p + n)), d * d * (2 + b * (2 + 3 * r) * ratio))

        # Reciprocal moment pullback (r as dummy for U)
        v_rec = 1 / (d * (r - z))
        L_rec = (v_rec - p) * (v_rec + n)
        w_rec = (r - z) ** 4
        _eq_field(w_rec * L_rec**2, (p * n) ** 2 * (r * r - 1) ** 2)
        _eq_field(w_rec * L_rec * v_rec * (v_rec + 1 / e), -p * n * (r * r - 1) * r / (z * d * d))
        _eq_field(w_rec * L_rec * v_rec * v_rec, -p * n * (r * r - 1) / d**2)

    # Part 2. Zero-force interpolation and transport, the zero of T, and the join at z_*.
    _, kb, Eb = sympy_field("k,E", QQ)
    zb = kb**2
    pb, nb = (1 + zb) / (2 * kb), (1 - zb) / (2 * kb)
    d_lim = (Eb / pb**2 - 1 / (Eb * nb**2)) / (pb + nb)
    c_lim = Eb / pb**2 - d_lim * pb
    _eq_field(c_lim, (nb * Eb / pb**2 + pb / (Eb * nb**2)) / (pb + nb))
    Hb = (Eb * (1 - zb) ** 3 + (1 + zb) ** 3 / Eb) / 2
    sigb = (Eb * (1 - zb) ** 3 - (1 + zb) ** 3 / Eb) / (2 * Hb)
    scale_b = (pb + nb) / (2 * pb * nb)
    _eq_field(c_lim, Hb * scale_b**2)
    _eq_field(d_lim, Hb * scale_b**3 * (zb + sigb))

    def f_zero(x):
        return _jet_poly(_jets(x)[0], (0, 0, c_lim, d_lim))

    Tb, Gb = _implicit_response(f_zero, pb, nb)
    _eq_field(Tb, 24 * zb * Hb * (zb + sigb) / (1 - zb * zb) ** 3)
    _eq_field(Tb, 12 * zb * (Eb / (1 + zb) ** 2 - 1 / Eb / (1 - zb) ** 2))
    _eq_field(Gb, -24 * zb**2 * (Eb**2 / (1 + zb) ** 4 - 1 / Eb**2 / (1 - zb) ** 4))
    Gbz = Gb.diff(kb) / (2 * kb)
    _eq_field(Gbz, 48 * zb * ((1 + zb) ** 6 - Eb**4 * (1 - zb) ** 6) / (Eb**2 * (1 - zb * zb) ** 5))
    _eq_field(Eb * Gb.diff(Eb) / 2 + (1 - zb * zb) * Gbz / 2, Gb / zb + _transport_BC(zb, Eb)[1])
    _eq_field(Tb * Eb * (1 - zb * zb) ** 2, 12 * zb * (Eb * (1 - zb) - 1 - zb) * (Eb * (1 - zb) + 1 + zb))

    # Joins at z_* = tanh(t/6) with kb = exp(t/6), E = kb^3
    Es = kb**3
    zs = (kb**2 - 1) / (kb**2 + 1)
    Ts = 24 * zs * zs * Es / (1 + zs) ** 3
    _eq_field(Ts, 12 * zs * (Es / (1 + zs) ** 2 - 1 / Es / (1 - zs) ** 2))
    _eq_field(Ts, 12 * zs**2 * (Es / (1 + zs) ** 2 + 1 / Es / (1 - zs) ** 2))
    Gs = Ts * (Ts / (2 * zs) - _transport_BC(zs, Es)[0] - 2 * (Es - 1 / Es))
    _eq_field(Gs, Ts * (Ts / (6 * zs) - 2 * (Es / (1 + zs) - 1 / Es / (1 - zs))))
    _eq_field(Gs, -24 * zs * zs * (Es**2 / (1 + zs) ** 4 - 1 / Es**2 / (1 - zs) ** 4))

    emit_domain(
        "cub:surface,cub:mirrorsurface,cub:poleedge,cub:zero,cub:gcz,cub:gcid",
        domain="0<z<1, p^2-n^2=1, a>0, |br|<a, E=exp(t/2)>1; pole b=3z; zero-force limit 1/a,b/a->0",
        denominators="Powers of 1-z^2, p, n, d, e, E, all strictly positive",
    )
    print("check_surface_endpoints_and_boundaries: OK")


def check_affine_motion_and_joint_match() -> None:
    """Verify affine motion formulas (cub:constant) and joint-match derivative coefficient (cub:Hder)."""
    require_assertions()

    _, A, U, V = sympy_field("A,U,V", QQ)
    B = 1 - A
    # Positive affine slope 0 < gamma = A*B < 1/4, U = exp(-A*t), V = exp(-B*t)
    c0 = 1 / (A * B)
    cb = c0 * (1 - U) / (V - U)
    ca = c0 - cb
    _eq_field(A**2 - A + A * B, 0)
    _eq_field(B**2 - B + A * B, 0)
    _eq_field(A * B * c0, 1)
    _eq_field(ca + cb, c0)
    _eq_field(ca * U + cb * V, c0)
    p = -ca * A - cb * B
    n = ca * A * U + cb * B * V
    z = (p - n) / (p + n)
    _eq_field(z, (A * (1 + U) / (1 - U) - B * (1 + V) / (1 - V)) / (A - B))
    _eq_field(1 / p, A * (1 - z + 2 * U / (1 - U)) / (1 + z))
    _eq_field((A - B) * (-A * U * z.diff(U) - B * V * z.diff(V)), 2 * (B**2 * V / (1 - V) ** 2 - A**2 * U / (1 - U) ** 2))

    # Zero affine slope gamma = 0: x'' + x' = -1, U = exp(-t), V = t
    t_var = V
    x_var = A * (1 - U) - t_var

    def dt_zero(expr):
        return expr.diff(V) - U * expr.diff(U)

    _eq_field(dt_zero(dt_zero(x_var)) + dt_zero(x_var), -1)
    c_zero = A - x_var / x_var.diff(A)
    p0, n0 = c_zero - 1, 1 - c_zero * U
    z0 = (p0 - n0) / (p0 + n0)
    _eq_field(z0, (1 + U) / (1 - U) - 2 / t_var)
    _eq_field(1 / p0, (1 - z0 + 2 * U / (1 - U)) / (1 + z0))

    # Moving section derivative partial_x z_W (cub:constant Step 4)
    pm, nm, Wm = A, U, V
    zm = (pm - nm) / (pm + nm)
    zx = zm.diff(pm) * (-1 - Wm / pm) + zm.diff(nm) * (1 - Wm / nm)
    _eq_field(zx, -2 / (pm + nm) + 2 * zm * Wm / (pm * nm))

    # Slope-gap coefficient at a joint match of z and W/V (cub:Hder)
    zj, wj, lj = A, U, V
    dz = (1 - zj * zj) / 2 - 2 * zj * wj
    dw = -(1 - zj * zj) * lj / 4 - wj * wj
    ddz = dz.diff(zj) * dz + dz.diff(wj) * dw
    _eq_field(ddz.diff(lj), zj * (1 - zj * zj) / 2)

    emit_domain(
        "cub:Hder,cub:constant",
        domain="0<beta<alpha<1 with U<V<1; separate beta=0 at t>0; p>n>0",
        identities=["z_gamma", "a/p", "dz_gamma/dt", "z_0", "dx_zW", "d(ddot z)/d(W') = z(1-z^2)/2"],
    )
    print("check_affine_motion_and_joint_match: OK")


def main() -> None:
    require_assertions()
    check_moving_section_and_series()
    check_affine_boundary()
    check_pole_boundary()
    check_velocity_polynomial_and_moments()
    check_surface_endpoints_and_boundaries()
    check_affine_motion_and_joint_match()
    print("cert_04_cubic: ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
