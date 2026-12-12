"""Exact algebraic and polynomial certificates for Section 9 (Positive-definite determinant:
ratio regimes and reduction theorems).

The tests cover the profile identities and sign estimates listed below.
The paper supplies the reductions, comparison arguments and continuation of the flights.
  - verify_reference_curvature : Lemma pos:weakpower (reference inverse-power curvature)
  - verify_tilted_slope        : Lemma pos:tilt (Z_*^{-k} curvature and q=1/3 rate weights)
  - verify_large1_columns      : Lemmas pos:signs and pos:large1 (column derivations, shifted & weighted tests)
  - verify_large2_shifts       : Lemma pos:large2 (left slope-cube, right pole ratios, b(x)<b(y), b(x)<57/100, m>=15/7 shift)
  - verify_large2_tail_rates   : Lemma pos:large2 (tail rate bounds on 9/5<m<2 and 2<=m<15/7)
  - verify_large2_tail_work    : Lemma pos:large2 (primitive/work identities, rational surplus, left/right work polynomials)
  - verify_large3_wall         : Lemma pos:large3 and Proposition pos:witness (tilt endpoint, node wall at eta/alpha, positive-roots wall identity)

Run:
  python -I -B certs/cert_09_posdef_ratios.py [--domains]
"""
from __future__ import annotations

import os
import sys

if not __debug__:
    raise RuntimeError("Certificates require Python assertions enabled (do not pass -O).")

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _kernel import (  # noqa: E402
    ZZ,
    Fraction,
    emit_domain,
    fmpz_mpoly_ctx,
    require_assertions,
    sp,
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


def _guard_factors(label: str, steps, faces: tuple[int, ...], factors) -> None:
    """Check strict positivity of each substitution denominator and listed original factor."""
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


def _guard_and_transform(poly, steps, faces: tuple[int, ...], factors, label: str):
    """Check the step denominators and supplied factors, then apply the ordered substitutions."""
    _guard_factors(label, steps, faces, factors)
    out = poly
    for step in steps:
        out = _pull_flint(out, *step)
    return out


def _assert_zero(*exprs) -> None:
    for e in exprs:
        assert e == 0, f"Expected exact zero, got {str(e)[:120]}"


# ---------------------------------------------------------------------------
# Helper: saddle height-derivative operator and primitive
# ---------------------------------------------------------------------------

def _saddle_slope(Y, x, m, A):
    """For H = x^k Y with k = m/(1+m), compute H' = x^2(k Y + x Y_x) / ((x-A)(1+x))."""
    return x**2 * (m / (1 + m) * Y + x * Y.diff(x)) / ((x - A) * (1 + x))


def _saddle_primitive(x, m, A):
    """Return (-F(x)) * x^{1+q} = (1+m)(x^2/m + (A-1)x + A/(m+2))."""
    return (1 + m) * (x**2 / m + (A - 1) * x + A / (m + 2))


# ---------------------------------------------------------------------------
# 1. Reference curvature (Lemma pos:weakpower)
# ---------------------------------------------------------------------------

def verify_reference_curvature() -> None:
    """Verify Lemma pos:weakpower: profile derivative identity and all 6 slope/curvature signs."""
    # Z_s = phi'/k is signed. The paper uses Z = |Z_s|. Also check the identity for xi - B.
    _, m_s, A_s, B_s, x_s = sympy_field("m,A,B,x", ZZ)
    k_s = m_s / (1 + m_s)
    C_s = (m_s * B_s + 1 + 2 * m_s) / (B_s - m_s)
    A0_s = 2 * (2 * m_s + 1) / (m_s + 3)
    Y_s = (x_s + B_s * C_s) / (1 + x_s)
    Z_s = x_s**2 * (x_s - B_s) * (x_s - C_s) / ((x_s - A_s) * (1 + x_s) ** 3)
    _assert_zero(
        Z_s - x_s**2 * (Y_s + x_s * Y_s.diff(x_s) / k_s) / ((x_s - A_s) * (1 + x_s)),
        2 * C_s - (3 + C_s) * B_s - (1 + B_s) * (m_s + 3) * (A0_s - B_s) / (B_s - m_s),
    )

    # FLINT polynomial certificates
    ctx = fmpz_mpoly_ctx.get(("m", "A", "B", "C", "x"))
    m, A, B, C, x = ctx.gens()
    M = (x - B) * (x - C) * (x - A) * (1 + x)
    dn = (
        2 * M
        - 3 * x * (M // (1 + x))
        + x * (M // (x - B))
        + x * (M // (x - C))
        - x * (M // (x - A))
    )
    ln = (m + 2) * M - (m + 1) * x * ((M // (1 + x)) + (M // (x - A)))
    h = m * dn**2 - ln * dn - (1 + m) * x * (dn.derivative(4) * M - dn * M.derivative(4))
    a0, a1 = 2 * (2 * m + 1), m + 3

    def certify(poly, right: bool, large: bool, which: str) -> int:
        if not right:
            first = (4, A * x, 1 + x)
        elif large:
            first = (4, B + C * x, 1 + x)
        else:
            first = (4, C * (2 + (3 + C) * x), (3 + C) * (1 + x))
        steps = [
            first,
            (1, a0, a1 * (1 + A)) if large else (1, B, 1 + A),
            (3, m * B + 1 + 2 * m, B - m),
            (2, a0 + (1 + 2 * m) * B * a1 if large else m * a1 + a0 * B, (1 + B) * a1),
            (0, 2 * m, 1 + m),
        ]
        factors = (x, 1 + x, 1 + m, 8 * a1, C - x, B - m)
        factors += (x - A, x - B) if right else (A - x, B - x)
        faces = (2,) if large else ()
        lbl = f"pos:weakpower:{'B>=A0' if large else 'B<A0'}:{'R' if right else 'L'}:{which}"
        out = _guard_and_transform(poly, steps, faces, factors, lbl)
        assert out.degrees()[3] == 0, f"Variable C not eliminated in {lbl}"
        return _assert_pos_flint(out, faces, lbl)

    for large, tag in ((False, "B<A0"), (True, "B>=A0")):
        hh = 8 * a1 * h - m * (a1 * B - a0) * dn**2 if large else h
        counts = (
            certify(-dn, False, large, "slope"),
            certify(-hh, False, large, "curvature"),
            certify(hh, True, large, "curvature"),
        )
        print(f"  pos:weakpower {tag:5s} -> term counts {counts}")


# ---------------------------------------------------------------------------
# 2. Tilted slope curvature and q=1/3 rate weights (Lemma pos:tilt)
# ---------------------------------------------------------------------------

def verify_tilted_slope() -> None:
    """Verify Lemma pos:tilt: Z_*^{-k} curvatures, all 9 q=1/3 rate tests, and x=54/125 margin."""
    ctx = fmpz_mpoly_ctx.get(("m", "A", "B", "C", "x"))
    m, A, B, C, x = ctx.gens()
    a0, a1 = 2 * (2 * m + 1), m + 3

    # Part A: Curvature of Z_*^{-k} on B <= A < xi, m < B < A0, 0 < m < 2 (including face A = B)
    M = (x - C) * (x - A) * (1 + x)
    dn = 2 * M - 3 * x * (M // (1 + x)) + x * (M // (x - C))
    ln = (m + 2) * M - (m + 1) * x * ((M // (1 + x)) + (M // (x - A)))
    h = m * dn**2 - ln * dn - (1 + m) * x * (dn.derivative(4) * M - dn * M.derivative(4))

    shape_counts = {}
    for side, first, side_facs in (
        ("left", (4, A * x, 1 + x), (A - x, C - x)),
        ("right", (4, C * (2 + (3 + C) * x), (3 + C) * (1 + x)), (x - A, C - x)),
    ):
        steps = [
            first,
            (1, (3 + C) * B + 2 * C * A, (3 + C) * (1 + A)),
            (3, m * B + 1 + 2 * m, B - m),
            (2, m * a1 + a0 * B, (1 + B) * a1),
            (0, 2 * m, 1 + m),
        ]
        lbl = f"pos:tilt:Zstar_curv:{side}"
        out = _guard_and_transform(
            -h if side == "left" else h,
            steps,
            (1,),
            (x, 1 + x, 1 + m, B - m) + side_facs,
            lbl,
        )
        assert out.degrees()[3] == 0
        shape_counts[side] = _assert_pos_flint(out, (1,), lbl)
    print(f"  pos:tilt Z_*^-k curvature -> {shape_counts}")

    # Part B: Rate weights at q=1/3 (reusing B, C as r, s)
    r, s = B, C
    t = A * r**3
    L = (1 - r**3) * (1 + t)
    M_w = (1 - s**3) * (A + s**3)
    d = (2 - t) * (1 - r**3) + r**3 * (1 + t)
    h_w = 3 * s**3 * (A + s**3) + A * (1 - s**3)
    U = 3 * ((3 - 6 * A) * r**4 + 2 * A * r**6 - 4 * (1 - A) * r**3 + 1)
    V = 3 * ((3 - 6 * A) * s**2 + 2 * A - 4 * (1 - A) * s**3 + s**6)

    # Confirm U, V match 4*A^(1/3)*r^4*i and 4*A^(1/3)*s^2*j directly from F at q=1/3
    _, A_f, r_f, s_f = sympy_field("A,r,s", ZZ)

    def F_q13(z):
        return -3 * A_f * z**2 / 2 + 3 * (1 - A_f) / z - 3 / (4 * z**4)

    i_f = F_q13(1) - F_q13(r_f)
    j_f = F_q13(1) - F_q13(1 / s_f)
    _assert_zero(
        4 * r_f**4 * i_f - 3 * ((3 - 6 * A_f) * r_f**4 + 2 * A_f * r_f**6 - 4 * (1 - A_f) * r_f**3 + 1),
        4 * s_f**2 * j_f - 3 * ((3 - 6 * A_f) * s_f**2 + 2 * A_f - 4 * (1 - A_f) * s_f**3 + s_f**6),
    )

    R_step = (2, 3 * r, 5 * (1 + r))
    A1_step = (1, 2 * s**3 + 6 * A, 3 * (1 + A))

    def test_w(lbl: str, poly, steps, facs) -> int:
        out = _guard_and_transform(poly, steps, (), facs, f"pos:tilt:weights:{lbl}")
        return _assert_pos_flint(out, (), lbl)

    c_r = test_w("r>=3/5", 28 * L**2 - 6 * d * U, [(1, 2 * A, 1 + A), (2, 3 + 5 * r, 5 * (1 + r))], (L,))
    c_s = [
        test_w(
            f"right_s[{idx}]",
            6 * V * h_w - 28 * M_w**2,
            [A1_step, (3, idx + (idx + 1) * s, 5 * (1 + s))],
            (M_w,),
        )
        for idx in range(5)
    ]
    direct = s**2 * h_w * L**2 - r**4 * d * M_w**2
    c_s2r2 = test_w("s>=2r^2", direct, [A1_step, (3, 2 * r**2 + s, 1 + s), R_step], (L, M_w))
    c_yle2 = test_w("y<=2", direct, [(1, 2 * s**3 * (1 + 3 * A), 3 * (1 + A)), (3, s, 1 + s), R_step], (L, M_w))
    N_w = (2 - t) * A + (5 + 2 * t) * s**3
    f_rem = N_w * V * h_w * L**2 - U * M_w**2 * (d * N_w - (A - 2 * s**3) * t * L)
    c_rem = test_w(
        "remaining",
        f_rem,
        [(1, 2 * s**3 + 2 * A, 1 + A), (3, 2 * r**2 * s, 1 + s), R_step],
        (L, M_w, N_w),
    )

    # Part C: Exact Fraction margin for y > C at x = 54/125
    x0 = Fraction(54, 125)
    gap = (
        Fraction(5, 6) ** 3
        * 4
        * (2 - x0) ** 4
        / 81
        * 98
        * (1 + x0) ** 3
        / (135 * x0**2)
        * ((2 - x0) / (1 + x0) - x0 / (2 - x0))
    )
    assert gap > 1
    emit_domain("pos:tilt:y>C_margin", endpoint=str(x0), lower_bound=str(gap))
    print(f"  pos:tilt weights -> r>=3/5:{c_r}, s5:{c_s}, s>=2r^2:{c_s2r2}, y<=2:{c_yle2}, rem:{c_rem}")


# ---------------------------------------------------------------------------
# 3. Column derivations and first large-ratio range (Lemmas pos:signs, pos:large1)
# ---------------------------------------------------------------------------

def _columns_flint(m, A, t, c_num, c_den):
    """Build cleared column test polynomials (L_f, L_b, L_p) for C = c_num / c_den, B_f = 0."""
    h = m * A + 2 * m + 1
    g = A - m
    N = (m + 2) * t**2 + m * (m + 2) * (A - 1) * t + A * m
    K = (t - m) ** 2 * (t - 2) + (A - m) * ((3 + m) * t - 2 * m)
    H = t**3 + 2 * A * (m + 1) * t**2 + A * (A * m + m + 3) * t + 2 * A**2 * m
    f = N * c_den * ((3 * g + h) * t - 2 * h) + c_num * (t - A) * (1 + t) ** 2 * (t * g - h)
    b = N * c_den * K - c_num * (t - A) ** 2 * (1 + t) ** 2 * (t - m)
    p = b * (t - A) ** 2 + A * (1 + t) ** 2 * (N * c_den * H - c_num * (t - A) ** 2 * (1 + t) ** 2 * (t + m * A))
    return f, b, p


def verify_large1_columns() -> None:
    """Verify Lemmas pos:signs and pos:large1: column identities, 18 shifted-height tests,
    and 9 weighted-shift tests."""
    # Part A: Exact symbolic derivation of columns f, -b, -p and derivatives from H
    _, m_s, A_s, x_s = sympy_field("m,A,x", ZZ)
    w_s, l_s = 1 + x_s, x_s - A_s
    Pi0 = 1 + m_s * (1 + A_s) ** 2 / (A_s - m_s)
    D0_s = Pi0 / A_s
    Z0 = (1 + m_s) * _saddle_slope((x_s + Pi0) / w_s, x_s, m_s, A_s) / m_s
    Z1 = (1 + m_s) * _saddle_slope(1 / w_s, x_s, m_s, A_s)
    Z2 = (1 + m_s) * _saddle_slope((1 + A_s) * x_s / (l_s * w_s), x_s, m_s, A_s)
    K_s = (x_s - m_s) ** 2 * (x_s - 2) + (A_s - m_s) * ((3 + m_s) * x_s - 2 * m_s)
    L_s = x_s**3 + 2 * A_s * (m_s + 1) * x_s**2 + A_s * (A_s * m_s + m_s + 3) * x_s + 2 * A_s**2 * m_s
    _assert_zero(
        Z0 - x_s**2 * (x_s - D0_s) / w_s**3,
        Z1 + x_s**2 * (x_s - m_s) / (l_s * w_s**3),
        Z2 - Z1 + A_s * x_s**2 * (x_s + m_s * A_s) / (l_s**3 * w_s),
        Z0.diff(x_s) - x_s * ((3 + D0_s) * x_s - 2 * D0_s) / w_s**4,
        Z1.diff(x_s) - x_s * K_s / (l_s**2 * w_s**4),
        (Z2 - Z1).diff(x_s) - A_s * x_s * L_s / (l_s**4 * w_s**2),
    )
    # Check K|_{A=x} = (x-m)*x*(1+x)
    _, m2, x2 = sympy_field("m,x", ZZ)
    K_at_x = (x2 - m2) ** 2 * (x2 - 2) + (x2 - m2) * ((3 + m2) * x2 - 2 * m2)
    _assert_zero(K_at_x - (x2 - m2) * x2 * (1 + x2))

    # Part B. For A >= 2 the upper endpoint in m is (9A - 8)/(5(A - 1)).
    # Test that face separately for A > 2. For A < 2 use 3/2 <= m < 2.
    ctx = fmpz_mpoly_ctx.get(("m", "A", "t"))
    m, A, t = ctx.gens()

    for case in ("A<2", "A>=2", "upper_face"):
        small = case == "A<2"
        polys = _columns_flint(m, A, t, 6 * (m + 3) ** 2 * (3 * m + 4), 125 * (m + 1)) if small else _columns_flint(m, A, t, m + 2, 1)
        for right in (False, True):
            first = (2, A + t, 1) if right else (2, (A if small else 2) * t, 1 + t)
            if small:
                steps = [first, (1, 2 * (2 * m + 1) + 2 * (m + 3) * A, (m + 3) * (1 + A)), (0, 3 + 4 * m, 2 + 2 * m)]
            else:
                second = (0, 9 * A - 8, 5 * (A - 1)) if case == "upper_face" else (0, 15 * (A - 1) + 2 * (9 * A - 8) * m, 10 * (A - 1) * (1 + m))
                steps = [first, second, (1, 2 + A, 1)]
            factors = (m, 1 + m, m + 2, A - m, 1 + t, t - A if right else A - t)
            faces = () if case == "upper_face" else (0, 1)
            counts = []
            for j, poly in enumerate(polys):
                col = "fbp"[j]
                lbl = f"pos:large1:{case}:{'R' if right else 'L'}:{col}"
                out = _guard_and_transform(poly, steps, faces, factors, lbl)
                if small and right and j == 1:
                    out = out * (10 + t) ** 25
                if (not small) and (not right) and j == 0:
                    out = out * (1 + 9 * t) ** 100 * (1 + A) ** 16
                if (not small) and (not right) and j == 1:
                    out = out * (1 + 9 * t) ** 25
                if case == "upper_face":
                    assert out.degrees()[0] == 0
                counts.append(_assert_pos_flint(out, faces, lbl))
            print(f"  pos:large1 {case:10s} {'R' if right else 'L'} -> {counts}")

    # Part C: 9 weighted-shift tests for 0 < m < 3/2, A >= A0
    def shifted_polys(chi, den):
        u_off = 4 * (2 * m + 1) ** 3 * (6 * (m + 3) ** 2 * (3 * m + 4) - 25 * (m + 1) * (10 * m + 1))
        v_off = 3125 * (2 - m) * (1 + m) ** 3
        f, b, p = _columns_flint(m, A, t, 10 * m * den + chi, 5 * den)
        f = t**2 * v_off * f - 5 * chi * u_off * (A - m) * (t - A) * (1 + t) ** 5
        return f, b, p

    for tag, left, edge in (("left", True, 1), ("right_chi0", False, 0), ("right_chi1", False, 1)):
        chi, den = (m * A**2 + (2 - m) * t**2, 2 * A**2) if left else (edge, 1)
        counts = []
        for col, poly in zip("fbp", shifted_polys(chi, den)):
            first = (2, 2 * (2 * m + 1) * t, (3 + m) * (1 + t)) if left else (2, A + t, 1)
            steps = [first, (1, 2 * (2 * m + 1) + (3 + m) * A, 3 + m), (0, 3 * m, 2 * (1 + m))]
            factors = (den, m, 1 + m, 2 - m, A - m, 1 + t, A - t if left else t - A)
            lbl = f"pos:large1:weighted:{tag}:{col}"
            out = _guard_and_transform(poly, steps, (1,), factors, lbl)
            if col == "b":
                out = out * ((1 + 9 * t) ** 2 if left else (3 + t) ** 3)
            counts.append(_assert_pos_flint(out, (1,), lbl))
        print(f"  pos:large1 weighted {tag:10s} -> {counts}")


# ---------------------------------------------------------------------------
# 4. Large-ratio shifts and slope-cube tests (Lemma pos:large2, Part I & IIa)
# ---------------------------------------------------------------------------

def verify_large2_shifts() -> None:
    """Verify Lemma pos:large2: left slope-cube curvature, right pole identities,
    b(x)<b(y) for y<=1+2m, b(x)<57/100, and m>=15/7 shift inequality."""
    # Symbolic check: left slope-cube matches 3*(H_L')^2 - H_L*H_L'' and both right pole ratios
    F_s, m_s, A_s, x_s, y_s, B_s, c_s, P_s = sympy_field("m,A,x,y,B,c,P", ZZ)
    k_s, q_s = m_s / (1 + m_s), 1 / (1 + m_s)
    Pi_s = 1 + m_s * (1 + A_s) ** 2 / (A_s - m_s) + B_s + P_s
    Y_L = (x_s + Pi_s) / (1 + x_s) + P_s * c_s * x_s / ((x_s - A_s) * (1 + x_s))
    z_L = _saddle_slope(Y_L, x_s, m_s, A_s)
    form_L = 3 * z_L**2 - x_s**3 * Y_L * z_L.diff(x_s) / ((x_s - A_s) * (1 + x_s))
    M_L = (A_s - x_s) * (1 + x_s)
    Q1_s = ((x_s + B_s + P_s) * (A_s - m_s) + A_s * (m_s * A_s + 2 * m_s + 1)) * (A_s - x_s) - P_s * c_s * x_s * (A_s - m_s)
    L1_s = (m_s + 1) * x_s * (Q1_s.diff(x_s) * M_L - Q1_s * M_L.diff(x_s)) + m_s * Q1_s * M_L
    H_L_cleared = 3 * L1_s**2 - (m_s + 1) * Q1_s * ((2 * L1_s + x_s * L1_s.diff(x_s)) * M_L - 3 * x_s * L1_s * M_L.diff(x_s))
    _assert_zero(form_L * (1 + m_s) ** 2 * (A_s - m_s) ** 2 * M_L**6 / x_s**4 - H_L_cleared)

    # Right pole ratios for J_1 = y^k/(1+y), J_2 = y^k/(y-A)
    w_s, l_s = 1 + y_s, y_s - A_s
    z_base = _saddle_slope(F_s(1), y_s, m_s, A_s)
    for v_s, (ratio, r1) in zip(
        (1 / w_s, 1 / l_s),
        (
            ((y_s - 2 + y_s * w_s * (A_s - m_s) / ((y_s - m_s) * l_s)) / (q_s * (y_s - m_s)), (y_s - m_s) / (m_s * w_s**2)),
            ((3 * y_s / l_s - y_s / (y_s + m_s * A_s) - 2 + y_s / w_s) / (y_s / l_s - k_s), (y_s + m_s * A_s) / (m_s * l_s**2)),
        ),
    ):
        z_v = _saddle_slope(v_s, y_s, m_s, A_s)
        _assert_zero(y_s**3 * v_s * z_v.diff(y_s) / (l_s * w_s * z_v**2) - ratio, z_v + r1 * z_base)

    # FLINT certificates
    ctx = fmpz_mpoly_ctx.get(("m", "x", "y", "A", "B", "c", "P"))
    m, x, y, A, B, c, P = ctx.gens()

    def check_7(lbl: str, poly, steps, faces: tuple[int, ...], mult=1) -> int:
        axes = {j for j, _, _ in steps}
        factors = (m, 1 + m, 2 + m, A - m)
        if 1 in axes:
            factors += (A - x, 1 + x)
        if 2 in axes:
            factors += (y - A, 1 + y, y + m * A)
        out = _guard_and_transform(poly, steps, faces, factors, f"pos:large2:{lbl}")
        if mult != 1:
            out = out * mult
        return _assert_pos_flint(out, faces, lbl)

    large_m = (0, 2 + m, 1)
    left_x = (1, 2 * x, 1 + x)

    M = (A - x) * (1 + x)
    Q = ((x + B + P) * (A - m) + A * (m * A + 2 * m + 1)) * (A - x) - P * c * x * (A - m)
    D = (m + 1) * x * (Q.derivative(1) * M - Q * M.derivative(1)) + m * Q * M
    H = 3 * D**2 - (m + 1) * Q * ((2 * D + x * D.derivative(1)) * M - 3 * x * D * M.derivative(1))
    c_lcurv = check_7("left_slope_cube", H, [left_x, (3, m * (1 + c) ** 2, 1), large_m], (0, 6))

    def N_f(s):
        return (m + 2) * s * s + m * (m + 2) * (A - 1) * s + A * m

    Bx, By = (2 - x) * N_f(x), (y - 2) * N_f(y)
    Dx, Dy = m * (m + 2) * (A - x) * (1 + x) ** 2, m * (m + 2) * (y - A) * (1 + y) ** 2

    c_init = check_7(
        "initial_right_rate",
        By * Dx - Bx * Dy,
        [left_x, (2, 1 + 2 * m + A * y, 1 + y), (3, m + (1 + 2 * m) * A, 1 + A), large_m],
        (0, 2),
    )
    c_57 = check_7(
        "left_rate_57_100",
        57 * Dx - 100 * Bx,
        [left_x, (3, m + A, 1), large_m],
        (0,),
        mult=(1 + 8 * x) ** 100,
    )
    h_shift = 100 * (m + 1) ** 4 * (m - 2) * (y - 2) * y**3 - (2 * m - 1) ** 2 * (57 * Dy - 100 * By) * (y + m * A)
    m_157 = (0, 15 + 7 * m, 7)
    c_sh_sm = check_7("shift_smaller_A", h_shift, [(2, 1 + 2 * m + y, 1), (3, m + (1 + 2 * m) * A, 1 + A), m_157], (0,))
    c_sh_lg = check_7("shift_larger_A", h_shift, [(2, y + A, 1), (3, 1 + 2 * m + A, 1), m_157], (0, 3))
    print(f"  pos:large2 shifts -> lcurv:{c_lcurv}, init:{c_init}, 57/100:{c_57}, sh_sm:{c_sh_sm}, sh_lg:{c_sh_lg}")


# ---------------------------------------------------------------------------
# 5. Tail rate column tests (Lemma pos:large2, Step 4b)
# ---------------------------------------------------------------------------

def verify_large2_tail_rates() -> None:
    """Verify Lemma pos:large2 tail rate bounds on 9/5<m<2 and 2<=m<15/7 plus rational bounds."""
    ctx = fmpz_mpoly_ctx.get(("m", "A", "t"))
    m, A, t = ctx.gens()

    # Range 1: 9/5 < m < 2 (P = 2, v = 0)
    for tag, c_num, c_den, num, den, exp in (
        ("remaining_left", 1, 1, 2 + 10 * t, 5 * (1 + t), 0),
        ("uniform_left", 107, 100, 2 * t, 5 * (1 + t), 64),
        ("shape_left", 9 * A - 2, 8 * A, 2 * t, 5 * (1 + t), 24),
        ("right", 4 * t + 15 * (A - 2), 4 * t, A + t, 1, 0),
    ):
        steps = [(2, num, den), (1, 2 + A, 1), (0, 9 + 10 * m, 5 * (1 + m))]
        factors = (c_den, m, 1 + m, 2 + m, A - m, 1 + t, t - A if tag == "right" else A - t)
        faces = (2,) if tag == "remaining_left" else ()
        counts = []
        for col, poly in zip("fbp", _columns_flint(m, A, t, (m + 2) * c_num, c_den)):
            lbl = f"pos:large2:tail_rates:m<2:{tag}:{col}"
            out = _guard_and_transform(poly, steps, faces, factors, lbl)
            if exp:
                out = out * (1 + 2 * t) ** exp * (1 + A) ** (exp // 8)
            counts.append(_assert_pos_flint(out, faces, lbl))
        print(f"  pos:large2 rates m<2   {tag:14s} -> {counts}")

    # Range 2: 2 <= m < 15/7 (P = m, v = m - 2)
    for tag, c_num, c_den, num, den, exp, faces in (
        ("remaining_left", m, 2, 2 + 10 * t, 5 * (1 + t), 0, (0, 2)),
        ("uniform_left", 7 + 50 * m, 100, 2 * t, 5 * (1 + t), 64, (0,)),
        ("shape_left", 4 * m * A + A - m, 8 * A, 2 * t, 5 * (1 + t), 24, (0,)),
        ("right", 4 * t + 15 * (A - m), 4 * t, A + t, 1, 0, (0,)),
    ):
        steps = [(2, num, den), (1, m + A, 1), (0, 14 + 15 * m, 7 * (1 + m))]
        factors = (c_den, m, 1 + m, 2 + m, A - m, 1 + t, t - A if tag == "right" else A - t)
        counts = []
        for col, poly in zip("fbp", _columns_flint(m, A, t, (m + 2) * c_num, c_den)):
            lbl = f"pos:large2:tail_rates:m>=2:{tag}:{col}"
            out = _guard_and_transform(poly, steps, faces, factors, lbl)
            if exp:
                out = out * (1 + 2 * t) ** exp * (1 + A) ** (exp // 8)
            counts.append(_assert_pos_flint(out, faces, lbl))
        print(f"  pos:large2 rates m>=2  {tag:14s} -> {counts}")

    emit_domain(
        "pos:large2:conversion_to_rates",
        source="pos:signs",
        condition="Z(x)=Z(y)<0 at the candidate interior maximum",
    )

    # Exact rational bounds for M_* = 15/7
    M_star = Fraction(15, 7)
    for d_val, cap in ((4, 18), (30, 9)):
        assert ((M_star + 2) * (1 + M_star / d_val) + Fraction(1, d_val**2)) * (1 + M_star / d_val) < cap
    assert Fraction(91, 83) * M_star < Fraction(12, 5)
    assert ((M_star + 2) * (1 + M_star * Fraction(7, 25)) + M_star * Fraction(12, 125)) * (1 + M_star * Fraction(12, 25)) < 18


# ---------------------------------------------------------------------------
# 6. Tail work and curvature inequalities (Lemma pos:large2, Part III)
# ---------------------------------------------------------------------------

def verify_large2_tail_work() -> None:
    """Check the profile identities, rational surplus and four work polynomials
    in pos:large2, with beta, 2*C_* and 1/(1 - 2q) evaluated at m throughout.
    """
    # Part A: Exact symbolic derivation of M, K, MT, J, B from H, F, P(t)
    _, m_s, x_s, alpha_s, p_s, c_s = sympy_field("m,x,alpha,p,c", ZZ)
    q_s, k_s = 1 / (m_s + 1), m_s / (m_s + 1)
    for left in (True, False):
        sig = 1 if left else -1
        y_s = x_s if left else (1 - x_s) / x_s
        ell_s = y_s / (1 + y_s) if left else x_s
        A_s = y_s * (1 + alpha_s) / alpha_s if left else y_s * alpha_s / (1 + alpha_s)
        rho_s = y_s * (1 + p_s) / p_s if left else y_s * p_s / (1 + p_s)
        S_s = y_s * (1 - c_s) / c_s
        M_s = sig * (k_s + y_s / (y_s - rho_s) + y_s / (y_s + S_s) - y_s / (y_s - A_s) - y_s / (1 + y_s))
        K_s = y_s * (-rho_s / (y_s - rho_s) ** 2 + S_s / (y_s + S_s) ** 2 + A_s / (y_s - A_s) ** 2 - 1 / (1 + y_s) ** 2)
        MT_s = M_s * (M_s + sig * (1 + q_s - y_s / (y_s - A_s) - y_s / (1 + y_s))) + K_s
        B_s = _saddle_primitive(y_s, m_s, A_s) / (sig * (A_s - y_s) * (1 + y_s))
        J_s = (y_s**2 / (2 * k_s) + (S_s - rho_s) * y_s / (1 - 2 * q_s) + rho_s * S_s / (2 * q_s)) / (
            sig * (rho_s - y_s) * (y_s + S_s)
        )
        _assert_zero(K_s - (alpha_s * (1 + alpha_s) - p_s * (1 + p_s) - ell_s * (1 - ell_s) + c_s * (1 - c_s)))
        if left:
            _assert_zero(
                M_s - (k_s + alpha_s - p_s - ell_s + c_s),
                MT_s - (M_s * (2 + 2 * alpha_s - p_s - 2 * ell_s + c_s) + K_s),
                J_s - ((1 + p_s) * (1 - c_s) / (2 * q_s) + (p_s - c_s - 2 * p_s * c_s) / (1 - 2 * q_s) + p_s * c_s / (2 * k_s)),
                B_s - ((1 + alpha_s) / (1 + q_s) + ((1 + alpha_s) * x_s - alpha_s) / q_s + alpha_s * x_s / k_s) / (1 + x_s),
            )
        else:
            _assert_zero(
                M_s - (q_s + alpha_s - p_s - ell_s - c_s),
                MT_s - (M_s * (1 + 2 * alpha_s - p_s - 2 * ell_s - c_s) + K_s),
                J_s - (p_s * (1 - c_s) / (2 * q_s) + ((1 + p_s) * (1 - c_s) - p_s * c_s) / (1 - 2 * q_s) + (1 + p_s) * c_s / (2 * k_s)),
                B_s - (1 / k_s + (A_s - 1) / (q_s * y_s) + A_s / ((1 + q_s) * y_s**2)) / ((1 - A_s / y_s) * (1 + 1 / y_s)),
            )

    # Part B: Exact rational surplus for J_R - (3/2) B_R > 5671/97440 > 1/20
    margin = Fraction(23, 24) * Fraction(11, 4) - Fraction(3, 2) * (
        Fraction(14, 9) + Fraction(22, 210) + Fraction(1, 1800)
    ) * Fraction(30, 29)
    assert margin == Fraction(5671, 97440) and margin > Fraction(1, 20)
    emit_domain("pos:large2:primitive_surplus", exact_margin=str(margin), lower_bound="1/20")

    # Part C: FLINT polynomial work certificates on 9/5<m<2 and 2<=m<15/7
    j, t, i, b, d = fmpz_mpoly_ctx.get(("j", "t", "i", "b", "d")).gens()

    counts = []
    for high in (False, True):
        # m=m0/m1. The box uses A>floor=2+9*max(0,m-2).
        # Only the box changes across m=2. The work inequalities are identical.
        if high:
            m0, m1 = 14 + 15*j, 7*(1+j)
            floor_n, floor_d = 9*m0-16*m1, m1
            name, faces = "m>=2", (0,)  # j=0 gives m=2
        else:
            m0, m1 = 10 + 9*j, 5*(1+j)
            floor_n, floor_d = 2, 1
            name, faces = "m<2", ()
        h = m0 + m1
        bn = (m0 + 2 * m1) * (3 * m0 + m1)
        bd = 2 * (m0 - m1) * (2 * m0 + m1)

        # Left. x=z/v<2/5, alpha<x/(floor-x), p>alpha and c<x/1000.
        # ell=l/C_d, alpha=a_n/A_d, p=e_n/A_d and c=s_n/S_d on both wings.
        # Put D=A_d*C_d*S_d. Then U=h*D*M, V=h*D^2*M*T.
        # R_p=2*A_d*S_d*m0*m1*(m0-m1)*J, Q_p=A_d*C_d*m0*m1*(m0+2*m1)*B.
        z, v = 2 * t, 5 * (1 + t)
        l, C_d = z, z + v
        a_n, A_d = floor_d * z * i, (floor_n * v - floor_d * z) * (1 + i)
        e_n = a_n + b * A_d
        s_n, S_d = z * d, 1000 * v * (1 + d)
        U = m0 * A_d * C_d * S_d + h * ((a_n - e_n) * C_d * S_d - l * A_d * S_d + s_n * A_d * C_d)
        V = (
            (2 * A_d * C_d * S_d + (2 * a_n - e_n) * C_d * S_d - 2 * l * A_d * S_d + s_n * A_d * C_d) * U
            + h
            * (
                (a_n * (A_d + a_n) - e_n * (A_d + e_n)) * (C_d * S_d) ** 2
                - l * (C_d - l) * (A_d * S_d) ** 2
                + s_n * (S_d - s_n) * (A_d * C_d) ** 2
            )
        )
        R_p = h * ((A_d + e_n) * (S_d - s_n) * m0 * (m0 - m1) + (e_n * S_d - s_n * A_d - 2 * e_n * s_n) * 2 * m0 * m1 + e_n * s_n * (m0 - m1) * m1)
        Q_p = h * ((a_n + A_d) * m0 * m1 * v + ((a_n + A_d) * z - a_n * v) * m0 * (m0 + 2 * m1) + a_n * z * m1 * (m0 + 2 * m1))
        # Clear 2*C_*+50*c-(J+beta*B)*T, with beta=bn/bd and T=V/(D*U).
        poly_left = (
            ((2 * h * bd * (m0 + 2 * m1) + 4 * h * m1 * bn) * S_d + 100 * bd * s_n * m1 * (m0 + 2 * m1))
            * U
            * (A_d * C_d) ** 2
            * S_d
            * m0
            * (m0 - m1)
            - (bd * R_p * (m0 + 2 * m1) * C_d + 2 * bn * Q_p * (m0 - m1) * S_d) * V
        )
        _guard_factors(f"pos:large2:work:{name}:left_den", (), faces, (m0, m1, m0 - m1, m0 + 2 * m1, h, bd, v, A_d, C_d, S_d))
        emit_domain(f"pos:large2:work:{name}:left_M", source="pos:signs", condition="U=h*A*C*S*M, M>0 on physical left wing")
        nleft = _assert_pos_flint(poly_left * (1 + 10 * b), faces, f"pos:large2:work:{name}:left")

        # Right. alpha<1/23, ell<alpha/(floor+(floor+1)*alpha), p<alpha, c<1/23.
        a_n, A_d = t * (1 + b), 23 * (1 + t) * (1 + b)
        l, C_d = floor_d * t * i, (floor_n * (23 + 24 * t) + floor_d * t) * (1 + i)
        e_n = t * b
        s_n, S_d = d, 23 * (1 + d)
        U = m1 * A_d * C_d * S_d + h * ((a_n - e_n) * C_d * S_d - l * A_d * S_d - s_n * A_d * C_d)
        V = (
            (A_d * C_d * S_d + (2 * a_n - e_n) * C_d * S_d - 2 * l * A_d * S_d - s_n * A_d * C_d) * U
            + h
            * (
                (a_n * (A_d + a_n) - e_n * (A_d + e_n)) * (C_d * S_d) ** 2
                - l * (C_d - l) * (A_d * S_d) ** 2
                + s_n * (S_d - s_n) * (A_d * C_d) ** 2
            )
        )
        R_p = h * (e_n * (S_d - s_n) * m0 * (m0 - m1) + ((A_d + e_n) * (S_d - s_n) - e_n * s_n) * 2 * m0 * m1 + (A_d + e_n) * s_n * (m0 - m1) * m1)
        # Clear J*T-1/(1-2*q)-c.
        poly_right = R_p * V - (h * S_d + s_n * (m0 - m1)) * 2 * U * A_d**2 * C_d * S_d * m0 * m1
        _guard_factors(f"pos:large2:work:{name}:right_den", (), faces, (m0, m1, m0 - m1, m0 + 2 * m1, h, A_d, C_d, S_d, U))
        nright = _assert_pos_flint(poly_right, faces, f"pos:large2:work:{name}:right")
        counts.append((nleft, nright))

    (c_wl1, c_wr1), (c_wl2, c_wr2) = counts
    print(f"  pos:large2 work -> m<2:(L:{c_wl1}, R:{c_wr1}), m>=2:(L:{c_wl2}, R:{c_wr2}), margin:{margin}")


# ---------------------------------------------------------------------------
# 7. Alternative node chart wall & witness wall identities (pos:large3, pos:witness)
# ---------------------------------------------------------------------------

def verify_large3_wall() -> None:
    """Verify Lemma pos:large3 (tilt endpoint, node wall at eta & alpha, slope-cutoff identities)
    and Proposition pos:witness (two-positive-damping-roots wall factorization)."""
    # Part A: Exact symbolic identities for tilt endpoint, slope cutoffs, and witness wall
    _, m_s, n_s, A_s, a_s, x_s = sympy_field("m,n,A,a,x", ZZ)
    M_s = m_s + n_s
    h_s = m_s * n_s / M_s
    Q_s = 1 + h_s
    a_h = h_s / Q_s
    v0_s = (m_s - n_s) / (2 * m_s * n_s + 3 * M_s)
    j2_s = n_s**2 / M_s
    b_s = n_s * (m_s - n_s) / M_s
    shape_s = (1 + Q_s) * (1 - 2 * Q_s) / ((1 - Q_s) * (1 + 2 * Q_s) ** 2)
    U_s = 1 - Q_s * (1 + Q_s) * (m_s - n_s) ** 2 / ((1 - Q_s) * (1 + 2 * Q_s) ** 2 * M_s)

    def B_wall(D1, C1):
        return (b_s * D1 - shape_s * b_s**2 * D1 + j2_s * U_s * C1) / (1 + n_s)

    d0_s, d1_s = B_wall(1, 1), B_wall(0, 1)
    kappa_s = d0_s - d1_s
    bD_s = h_s * (1 - A_s) ** 2 / (h_s - Q_s * A_s)
    t_s = 1 - (n_s + 3) / ((1 + n_s) * (2 * h_s + 3))
    eta_a = (a_s * A_s + 2 * a_s - 1) / (a_s + A_s)
    alpha_a = (a_s * (2 * A_s + 3) - 1) / (2 + (3 - a_s) * A_s)

    _assert_zero(
        (2 * m_s - 1) ** 2 - 4 * (m_s - 2) * (m_s + 1) - 9,
        A_s + n_s * v0_s + B_wall(-1 - A_s, -1 - A_s + bD_s) - (A_s - n_s * v0_s) * (A_s - t_s) / (Q_s * A_s - h_s),
        h_s * (kappa_s - n_s * v0_s) - n_s * v0_s * t_s,
        t_s - a_h - (n_s * (2 + h_s) - h_s) / ((1 + n_s) * Q_s * (2 * h_s + 3)),
        (x_s + a_s) * (A_s - x_s) ** 2 - A_s * (a_s * A_s - x_s) * (1 + x_s) ** 2 - x_s * (1 + A_s) * (x_s**2 + a_s * (1 - A_s) * x_s + A_s * (1 - 2 * a_s)),
        (A_s * eta_a) ** 2 + a_s * (1 - A_s) * A_s * eta_a + A_s * (1 - 2 * a_s) - A_s**2 * (1 + A_s) * (1 - a_s) ** 3 / (A_s + a_s) ** 2,
        (A_s - x_s) * (1 + x_s) - (a_s * A_s - x_s) * (3 * (1 + x_s) + 2 * (A_s - x_s)) - (2 + (3 - a_s) * A_s) * (x_s - A_s * alpha_a),
    )

    # Tilt endpoint at n = 3m/(m^2 + m - 3)
    m_sym, n_sym, A_sym, b_sym, r_sym = sp.symbols("m n A b r")
    Qo = 1 / (1 + m_sym)
    ko = 1 - Qo
    Lo2 = (2 * ko + n_sym) ** 2 / (ko + n_sym)
    go = Qo * (1 + Qo) / (1 + 2 * Qo) ** 2
    uo = 1 / Lo2 - go / ko
    n_lo = 3 * m_sym / (m_sym**2 + m_sym - 3)
    ratio = sp.factor(go / (4 * ko * Qo * (1 + Qo) * uo))
    assert sp.factor(ratio.subs(n_sym, n_lo) - (2 * m_sym - 1) ** 2 / (4 * (m_sym - 2) * (m_sym + 1))) == 0
    assert sp.factor((m_sym * n_sym / (m_sym + n_sym)).subs(n_sym, n_lo) - 3 / (m_sym + 1)) == 0

    # Part B: Continuous wall positivity for z = eta, alpha on m=2+b, n=3m(1+r)/(m^2+m-3+3r), A > m*v0
    M = m_sym + n_sym
    h = m_sym * n_sym / M
    q = 1 + h
    a = h / q
    v0 = (m_sym - n_sym) / (2 * m_sym * n_sym + 3 * M)
    t_b = n_sym * (m_sym - n_sym) / M
    gamma = q * (1 + q) / (1 + 2 * q) ** 2
    U = 1 + gamma * (m_sym - n_sym) ** 2 / (M * h)
    d1 = n_sym**2 * U / (M * (1 + n_sym))
    d0 = d1 + t_b * (1 - t_b * (1 + q) * (1 - 2 * q) / ((1 - q) * (1 + 2 * q) ** 2)) / (1 + n_sym)
    eta = (a * A_sym + 2 * a - 1) / (A_sym + a)
    alpha = (a * (2 * A_sym + 3) - 1) / (2 + (3 - a) * A_sym)
    phi = -eta * A_sym
    nh = 3 * m_sym * (1 + r_sym) / (m_sym**2 + m_sym - 3 + 3 * r_sym)
    shift = m_sym * v0

    # Guard denominators of nh and shift(nh)
    for h_den in (sp.denom(nh), sp.denom(sp.factor(shift.subs(n_sym, nh)))):
        p_den = sp.Poly(h_den.subs(m_sym, b_sym + 2), b_sym, r_sym, domain=ZZ)
        assert min(p_den.coeffs()) > 0 and p_den.as_expr().subs(r_sym, 0) != 0

    wall_counts = {}
    for label, z_expr in (("eta", eta), ("alpha", alpha)):
        expr = n_sym * v0 - z_expr * (z_expr * A_sym + d0 * (1 - A_sym) - d1 * (1 - phi))
        num_e, den_e = sp.fraction(sp.factor(expr))
        counts = []
        for poly in (num_e, den_e):
            raw = sp.Poly(poly, A_sym)
            total = 0
            for idx in range(raw.degree() + 1):
                coef = sp.factor(
                    sum(
                        sp.binomial(j_k, idx) * raw.nth(j_k) * shift ** (j_k - idx)
                        for j_k in range(idx, raw.degree() + 1)
                    )
                )
                for part in sp.fraction(sp.factor(coef.subs(n_sym, nh))):
                    q_poly = sp.Poly(part.subs(m_sym, b_sym + 2), b_sym, r_sym, domain=ZZ)
                    assert min(q_poly.coeffs()) > 0
                    assert q_poly.as_expr().subs(r_sym, 0) != 0
                    total += len(q_poly.coeffs())
            counts.append(total)
        wall_counts[label] = tuple(counts)
        emit_domain(
            f"pos:large3:wall:{label}",
            m="b+2",
            n=str(nh),
            A=f"a+({shift})",
            variables=["a", "b", "r"],
            zero_allowed=["r"],
            term_counts=list(counts),
        )
    print(f"  pos:large3 wall -> {wall_counts}")


def run_all() -> None:
    require_assertions()
    print("Running cert_09_posdef_ratios.py ...")
    verify_reference_curvature()
    verify_tilted_slope()
    verify_large1_columns()
    verify_large2_shifts()
    verify_large2_tail_rates()
    verify_large2_tail_work()
    verify_large3_wall()
    print("cert_09_posdef_ratios.py: ALL 7 certificate suites passed.")


if __name__ == "__main__":
    run_all()
