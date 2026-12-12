"""Exact algebraic and rational-Taylor certificates for Section 7 (One Real Angular Direction).

Checks polynomial signs, identities and rational exponential bounds used in
Section 7, including the interpolated slope comparison,
the primitive at the damping root and the double-angle identities.

Assertions must be enabled. The ordered FLINT substitutions check each
substitution denominator and the listed original factors on the indicated
faces. The paper justifies the physical domains, including the sign of V0
in one:aboveres. Use --domains to list the recorded tests.
"""
from __future__ import annotations

import sys
from collections import Counter, defaultdict
from pathlib import Path

# Allow running both as `python certs/cert_07_one_direction.py` and via import.
_CERTS_DIR = str(Path(__file__).resolve().parent)
if _CERTS_DIR not in sys.path:
    sys.path.insert(0, _CERTS_DIR)

from _kernel import (  # noqa: E402
    Fraction,
    QQ,
    assert_eq_zero,
    assert_positive_flint,
    divide_exact,
    emit_domain,
    fmpz_mpoly_ctx,
    require_assertions,
    sp,
    substitute_flint,
    sympy_field,
)

require_assertions()


# ---------------------------------------------------------------------------
# Homogeneous Horner pullback and positive-denominator guarding (python-flint)
# ---------------------------------------------------------------------------

def _pull_flint(f, axis: int, num, den):
    """Homogeneous Horner evaluation of f(..., axis=num/den, ...) * den^deg_axis(f)."""
    if type(f) is int or not f:
        return f
    degree = int(f.degrees()[axis])
    if degree == 0:
        return f
    ctx = f.context()
    parts = [{} for _ in range(degree + 1)]
    for powers, coeff in f.terms():
        other = list(powers)
        deg_j, other[axis] = other[axis], 0
        parts[deg_j][tuple(other)] = coeff
    acc = ctx.from_dict(parts[-1])
    power = 1
    for coeffs in reversed(parts[:-1]):
        power = power * den
        acc = acc * num + ctx.from_dict(coeffs) * power
    return acc


def _assert_positive_face_flint(f, faces: tuple[int, ...] = ()) -> int:
    """Assert f has strictly positive integer coefficients and survives the joint face."""
    if type(f) is int:
        assert f > 0, f"Nonpositive integer multiplier: {f}"
        return 1
    assert f, "Zero polynomial where strictly positive polynomial required"
    coeffs = f.coeffs()
    assert coeffs and min(coeffs) > 0, f"Nonpositive coefficient in {str(f)[:120]}"
    if faces:
        assert any(
            all(p[j] == 0 for j in faces) for p, _ in f.terms()
        ), f"Polynomial vanishes on admitted closed face {faces}: {str(f)[:120]}"
    return len(coeffs)


def transform_flint(f, steps, faces: tuple[int, ...] = (), factors=(), label: str = ""):
    """Check positivity of each step denominator and supplied factor, then pull back f."""
    for h in reversed(range(len(steps))):
        den = steps[h][2]
        for step in steps[h + 1 :]:
            den = _pull_flint(den, *step)
        _assert_positive_face_flint(den, faces)
    for fac in factors:
        cur = fac
        for step in steps:
            cur = _pull_flint(cur, *step)
        _assert_positive_face_flint(cur, faces)
    objs = [x for _, n, d in steps for x in (n, d)] + list(factors)
    names = next((x.context().names() for x in objs if type(x) is not int), ())
    emit_domain(
        label,
        variables=list(names),
        zero_allowed=[names[j] for j in faces],
        steps=[[names[j], str(n), str(d)] for j, n, d in steps],
        positive_before_steps=[str(x) for x in factors],
    )
    out = f
    for step in steps:
        out = _pull_flint(out, *step)
    return out


def _padded_flint(P, y, zero_axis: int, degree: int):
    """For P in Z[n, v, w, y] whose zero_axis=0 slice is a square, certify all remaining
    slices positive after multiplying mixed-sign slices in y by (1+y)^degree."""
    groups = defaultdict(int)
    for (i, j, k, h), coeff in P.to_dict().items():
        if (i, j, k)[zero_axis]:
            groups[i, j, k] += int(coeff) * y**h
    counts = Counter()
    for key, group in groups.items():
        if min(group.to_dict().values()) < 0:
            counts[key[zero_axis]] += 1
            weighted = group * (1 + y) ** degree
            assert_positive_flint(weighted)
            exponents = [a[3] for a in weighted.to_dict()]
            assert len(exponents) == max(exponents) - min(exponents) + 1
    return sorted(counts.items())


# ---------------------------------------------------------------------------
# 1. Chart slope bounds and primary decomposition identities
# ---------------------------------------------------------------------------

def _check_slope_interpolation(k, x, A, E1):
    """Derive the small-position bound from H and retain f on both sides."""
    D, E, f, KP = sp.symbols("D E f KP")
    t = x / (1 + x)
    # H = x^k S. Take its height derivative before eliminating D.
    S = (x - D + E / (x - A)) / (1 + x)
    d = x**2 * (k * S + x * sp.diff(S, x)) / ((x - A) * (1 + x))
    L = x / (k - t)
    v = x + (A - x) * L / (A - x + L)
    G = x * t**2 / (A - x) * ((v - x + f * KP) / L - 1)
    assert_eq_zero(sp.together(d.subs(D, v + E / (v - A) + f * KP) - G))
    bound = 4 * k**2 / 5
    minus_G0 = x * t**2 * L / ((A - x) * (A - x + L))
    assert_eq_zero(sp.together(f * bound - G - (1 - f) * minus_G0 - f * (bound - G.subs(f, 1))))

    # For x > A and 0 < k < 1 this decomposition gives E_f > f * bound.
    E0 = x * t**2 / (x - A)
    residual = (((9 - 4 * k) * t - 4 * k * (2 - k))**2 + 4 * k**2 * (1 - k) / 5) / (9 - 4 * k)
    residual += A * (3 * t - 2 * k)**2 / (x - A)
    Ef = (1 - f) * E0 + f * E1
    assert_eq_zero(sp.together(Ef - f * bound - (1 - f) * E0 - f * residual))

    # Exact sign and scaling checks. The unweighted bound can exceed d_y.
    r = sp.Rational
    assert E1.subs({k: r(1, 2), x: r(1, 2), A: 1}) == r(5, 18)
    sample = {k: r(1, 2), A: r(1, 8), x: r(1, 4), D: r(1, 24), E: -r(1, 192), f: r(1, 800)}
    assert (f * bound).subs(sample) < Ef.subs(sample) < d.subs(sample) == r(46, 375) < bound.subs(sample)


def verify_chart_identities() -> None:
    """Check slope, primitive, reweighting, double-angle and decomposition identities."""
    emit_domain(
        "chart_identities",
        chart_sign=[1, -1],
        labels=["one:oppslopes", "one:opp", "one:paired", "one:dilate", "one:shift", "one:small", "one:negres"],
    )
    # Common extremal slope bound E_1 in both opposite-zero (s=1) and reflected (s=-1) charts.
    k, x, A = sp.symbols("k x A")
    q = 1 - k
    for s_val in (1, -1):
        p_val = x / (x + s_val)
        FJ = (x + s_val) * (-s_val / k + (1 - s_val * A) / (q * x) - A / ((1 + q) * x**2))
        lower = 4 * s_val * k * q * (1 + q) * FJ
        E1 = 4 * k * (k - p_val) * (1 - k + p_val) + x / (x - A) * (3 * p_val - 2 * k) ** 2
        assert_eq_zero(E1 - p_val**2 * (x + (k - p_val) * lower) / (x - A))
        if s_val == 1:
            _check_slope_interpolation(k, x, A, E1)

    # F(x) = x^(-q) S(x). Check its derivative and value at A independently.
    m = k / q
    S = -x / k + (1 - A) / q - A / ((1 + q) * x)
    assert_eq_zero(x**2 * (sp.diff(S, x) - q * S / x) + (x - A) * (1 + x))
    assert_eq_zero(S.subs(x, A) - (m - (m + 2) * A) / (k * (1 + q)))

    # A dilation reweights the paired density by an increasing factor for lambda > 1.
    lam = sp.Symbol("lambda")
    assert_eq_zero(sp.diff((1 + lam * x) / (1 + x), x) - (lam - 1) / (1 + x)**2)

    # With z = exp(2mt), coth(mt) and tanh(mt) are rational in z.
    z = sp.Symbol("z")
    coth = (z + 1) / (z - 1)
    a_m, a_2m, r = m * coth, 2 * m * coth.subs(z, z**2), 1 / coth
    assert_eq_zero(a_2m - a_m - m * r)
    assert_eq_zero(a_2m - (1 + r**2) * a_m)
    # Now z = exp(2t), so sinh(2t) = (z - 1/z)/2.
    assert_eq_zero(2 * coth.subs(z, z**2) - 2 * coth + 4 / (z - 1 / z))

    # Upper-pair decomposition G = (gamma + tau) F + Psi + J and J_omega for -1 < q < 0 (one:small).
    b, y, z, K, tau, U, V = sp.symbols("b y z K tau U V")
    F_expr = y * z / (1 + b) - (1 + K) * z / b - K * z / ((1 - b) * y)
    G0 = y * z * (tau / (1 + b) + U / (y - 1) + V / (y - K))
    Psi = (U + V + tau * (1 + K) / b) * z + U * z / (y - 1) + tau * K * z / ((1 - b) * y)
    J_expr = K * V * z / (y - K)
    assert_eq_zero(G0 - tau * F_expr - Psi - J_expr)
    Jy = sp.diff(J_expr, y) + sp.diff(J_expr, z) * b * z / y
    Fy = sp.diff(F_expr, y) + sp.diff(F_expr, z) * b * z / y
    assert_eq_zero(Jy / Fy + K * V * y * ((1 - b) * y + b * K) / ((y - 1) * (y - K) ** 3))

    # Physical sign identity R_1 = (M+mz)^2 (m+1)(1-z)/(mz) * (A*b_* - T) (one:shellsign / one:reflectsign).
    m, zs, L, M = sp.symbols("m zs L M")
    S_expr = ((m + 2) * M - m) * L
    T_expr = m * zs * L
    A_expr = m * zs * (1 + L) / (M + m * zs)
    bstar = (zs + S_expr + T_expr) / (1 - zs)
    R1 = (M + m * zs) * (m + 1) * ((1 + L) * (zs + S_expr + T_expr) - L * (1 - zs) * (M + m * zs))
    assert_eq_zero(R1 - (M + m * zs) ** 2 * (m + 1) * (1 - zs) / (m * zs) * (A_expr * bstar - T_expr))


# ---------------------------------------------------------------------------
# 2. Small-position positive-index slope bound (one:oppslopes Step 2)
# ---------------------------------------------------------------------------

def verify_small_positive_slope() -> None:
    """Certify G_1 < 4 k^2 / 5 for 0 < k < 1, 0 < T = t/k <= 4/9, e = (A-x)/x > 0
    using two positive integer-polynomial orthant substitutions in python-flint."""
    emit_domain(
        "small_positive_slope",
        ref="one:oppslopes",
        k="(0, 1)",
        T="(0, 4/9]",
        e="(0, 1) union [1, infinity)",
        substitutions=["k=u/(1+u)", "T=4/(9*(1+v))", "e=w/(1+w) or e=1+w"],
    )
    k, T, e = sp.symbols("k T e")
    q, t = 1 - k, k * T
    x = t / (1 - t)
    L, A = x / (k - t), x * (1 + e)
    v = x + (A - x) * L / (A - x + L)
    KPhi = 4 * (1 + v) * ((1 + q) * q + k * (1 + q) * (A - 1) / v + k * q * A / v**2)
    G1 = t**2 / e * ((v - x + KPhi) / L - 1)
    scale = e * (1 + e * k * (1 - T)) * (1 + e + e * k * (1 - T)) ** 2
    P_sym = sp.Poly(sp.factor((4 - 5 * G1 / k**2) * scale), k, T, e, domain=sp.ZZ)
    assert P_sym.degree_list() == (4, 4, 4)

    source = fmpz_mpoly_ctx.get(["k", "T", "e"])
    P = source.from_dict({exp: int(c) for exp, c in P_sym.terms()})
    u, v_gen, w = fmpz_mpoly_ctx.get(["u", "v", "w"]).gens()
    for en, ed, expected_terms, expected_min in ((w, 1 + w, 125, 14580), (1 + w, 1, 120, 7280)):
        B = substitute_flint(P, [u, 4, en], [1 + u, 9 * (1 + v_gen), ed])
        assert assert_positive_flint(B) == expected_terms
        assert min(B.to_dict().values()) == expected_min
        assert B.to_dict()[0, 0, 0] > 0  # Strictly positive on closed faces v=0 (T=4/9) and w=0 (e=1)


# ---------------------------------------------------------------------------
# 3. Shell mean inequalities (one:opp Step 3 and one:negres Steps 3a-3b)
# ---------------------------------------------------------------------------

def verify_shell_means() -> None:
    """Certify N_1 = R_1^2 (1 - P_1/D_1) > 0 across all six parameter ranges for
    the paired mean inequalities (one:shell and one:reflect)."""
    emit_domain(
        "shell_means",
        labels=["one:opp", "one:shell", "one:shellsign", "one:negres", "one:reflect", "one:reflectsign"],
        q_ranges=["(0,1)", "(-1,-1/2) direct", "(-1/2,0) direct", "(-1/2,0) reflected", "(-1,-1/2) reflected", "(-inf,-1) reflected"],
        padding_powers=[24, 24, 36],
    )
    m, z, L, M = fmpz_mpoly_ctx.get(["m", "z", "L", "M"]).gens()
    d, B, beta = M + m * z, m * z * (1 + L), 1 - z
    S, T = ((m + 2) * M - m) * L, m * z * L
    b = z + S + T
    H, J = B * b - T * d * beta, d * b + beta * (B - d * S)
    R = divide_exact(d * (m + 1) * H, m * z)
    r_poly = (m + 2) * H**2 * d + m * (m + 2) * (B - d) * H * J + m * B * J**2
    N1 = R**2 - divide_exact(4 * d * beta * (J + H) * r_poly, (b * J - beta * H) * (m * z) ** 2)
    B1 = m * L + M + m * z + m
    N0 = (R - 2 * beta * B1 * (1 + S + T)) ** 2
    assert len(N1.to_dict()) == 338 and tuple(N1.degrees()) == (6, 6, 4, 4)

    # Exact explicit factorization for m > 0 (0 < q < 1, one:opp Step 3).
    v_lin = M - 1
    Q0 = (1 + (m * z + 2) * L) * (m + 1 + (m + 3) * z * (1 + m * z) * L + (2 + m * (m + 3) * z) * L**2)
    Q1 = (
        1
        + (2 * m + 4 + (m**2 + 3 * m + 3) * z) * L
        + (3 * m + 4 + (m**3 + 4 * m**2 + 7 * m + 10) * z + m * (3 * m + 7) * z**2) * L**2
        + (m + 2) * (4 + m * (m + 4) * z) * L**3
    )
    Q2 = L * (m + 2) * (1 + (m + 1 + 2 * z) * L + (m + 2) * L**2)
    assert N1 == N0 + 4 * B1 * beta * (m + 1) * v_lin * (Q0 + Q1 * v_lin + Q2 * v_lin**2)
    for factor in (B1, Q0, Q1, Q2):
        assert_positive_flint(factor)

    n, v, w, y = fmpz_mpoly_ctx.get(["n", "v", "w", "y"]).gens()
    # Direct 390-term orthant certificate for 0 < q < 1 (m=n, z=y/(1+y), L=v, M=1+w).
    assert assert_positive_flint(substitute_flint(N1 - N0, [n, y, v, 1 + w], [1, 1 + y, 1, 1])) == 390

    # Range -1/2 < q < 0: direct (one:shell, N=3+n, z=-y/n) and reflected (one:reflect, N=3+n, z=1+y).
    h = n + 3
    P_dir_hi = divide_exact(substitute_flint(N1, [-h, -y, h * y * (1 + v), 1], [1, n, n, 1 + w]), n**2)
    assert _padded_flint(P_dir_hi, y, 2, 24) == [(1, 40), (2, 26), (3, 25), (4, 36)]

    P_ref_hi = substitute_flint(N1, [-h, 1 + y, -h * (1 + y) * (1 + v), 1], [1, 1, 1, 1 + w])
    assert assert_positive_flint(P_ref_hi) == 2328
    assert any(exp[0] == 0 for exp in P_ref_hi.to_dict())

    # Range -1 < q < -1/2: direct (one:shell, N=(3+2n)/(1+n), z=-y) and reflected (one:reflect, z=1+y(1+n)/n).
    h_lo, D_lo = 3 + 2 * n, 1 + n
    P_dir_lo = substitute_flint(N1, [-h_lo, -y, h_lo * y * (1 + v), 1], [D_lo, 1, D_lo, 1 + w])
    assert assert_positive_flint(P_dir_lo) == 1850
    assert any(exp[0] == 0 for exp in P_dir_lo.to_dict())

    Z_lo = n + y * D_lo
    P_ref_lo = divide_exact(
        substitute_flint(N1, [-h_lo, Z_lo, -h_lo * Z_lo * (1 + v), 1], [D_lo, n, n * D_lo, 1 + w]),
        n**2,
    )
    assert _padded_flint(P_ref_lo, y, 2, 24) == [(1, 79), (2, 56), (3, 33), (4, 27)]

    # Range q < -1, reflected (one:negres Step 3b, N=(2+n)/(1+n), z=1+y/(1+2n)).
    # Here v represents r and w represents d from the proof.
    h_hf, U_hf, Z_hf, B_hf = 2 + n, 1 + 2 * n, 1 + 2 * n + y, n * (2 + n)
    for lower in (True, False):
        den = B_hf * (1 + v) if lower else B_hf
        wn = 2 * D_lo * v if lower else 2 * D_lo * (1 + v)
        vn = v if lower else 1
        nums = (-h_hf, Z_hf, -h_hf * Z_hf * (den * (1 + w) + vn) * (den + wn), den)
        dens = (D_lo, U_hf, D_lo * U_hf * (1 + w) * den**2, den + wn)
        for den_item in dens:
            assert_positive_flint(den_item)
        P_hf = divide_exact(substitute_flint(N1, nums, dens), U_hf**2)
        if lower:
            assert _padded_flint(P_hf, y, 1, 36) == [(1, 110), (2, 115), (3, 107)]
        else:
            assert assert_positive_flint(P_hf) == 10989
            assert any(exp[1] == 0 for exp in P_hf.to_dict())  # Face r=0 (w=W_0)


# ---------------------------------------------------------------------------
# 4. Negative-index five-triangle and unequal-range slope tests
# ---------------------------------------------------------------------------

def verify_negative_index_slopes() -> None:
    """Check the scaled mean identity and six weak inequalities on the five closed
    triangles (one:oppslopes Step 3 and one:negres Step 6). Check strict positivity
    of the two-square remainder for kappa > 1, 1 < z < k <= t.
    """
    # Evaluate the three moments on [x,Tx] with Xp = x^p and Tp = T^p.
    _, x, T, p, Xp, Tp = sympy_field("x,T,p,Xp,Tp", QQ)
    M, N = (Tp - 1) / p, (Tp / T - 1) / (p - 1)
    I0, I1, I2 = Xp * N / x, Xp * M, x * Xp * (T * Tp - 1) / (p + 1)
    assert (1 + p) * (I1 + I2) - x * (p * T + 1) * (I0 + I1) == Xp * (
        x * (T - 1 - M) + (1 + p) * M - (p * T + 1) * N
    )
    chain = [(0, 0), (2, 0), (3, 0), (6, 0), (4, 2), (3, 3)]
    emit_domain(
        "negative_index_slopes",
        labels=["one:oppslopes", "one:negindex", "one:negres", "one:highslope"],
        centre=[2, 2],
        chain=chain,
        scale=6,
        denominator="6*(w0+w1+w2)",
        barycentric="homogeneous (w0,w1,w2) >= 0, w0+w1+w2 > 0",
    )
    h, w0, w1, w2 = fmpz_mpoly_ctx.get(["h", "w0", "w1", "w2"]).gens()
    for p_v, q_v in zip(chain, chain[1:]):
        X = 6 * (w0 + w1 + w2)
        a = 2 * w0 + p_v[0] * w1 + q_v[0] * w2
        b = 2 * w0 + p_v[1] * w1 + q_v[1] * w2
        # Four endpoint tests for 0 < p < 1/2 (one:oppslopes) and 1/2 < kappa < 1 (one:negres).
        for rn, rd, pn, pd in (
            (1, 2 * (1 + h), 1, 2 * (1 + h)),            # p = r <= 1/2
            (1 + 2 * h, 2, 1, 2),                        # p = 1/2 <= r
            (1 + 2 * h, 2 * (1 + h), 1 + 2 * h, 2 * (1 + h)),  # kappa = r in [1/2, 1]
            (1 + h, 1, 1, 1),                            # kappa = 1 <= r
        ):
            U = a * (X * pd - b * (pd - 2 * pn)) * (X - 3 * b) ** 2
            V = b * (X * pd - a * (pd - 2 * pn)) * (X - 3 * a) ** 2
            L = 4 * (pd + pn) * (a - b) ** 2 * (X - a - b) * X
            assert_positive_flint((rd + rn) * (rn * U + rd * V) - L * rn * rd)
        # Two high-fold tests for kappa = 1 + h > 1 (one:negres Step 6).
        kap = 1 + h
        B_pol = a * (X + (2 * kap - 1) * b)
        S_pol = (X - 3 * b) ** 2
        I_pol = B_pol * S_pol
        J_pol = b * (X + (2 * kap - 1) * a) * (X - 3 * a) ** 2
        L_pol = 4 * (1 + kap) * (a - b) ** 2 * (X - a - b) * X
        u_pol = kap * (a - b)
        assert_positive_flint(S_pol * u_pol**2 * X**2 + (I_pol + J_pol - L_pol) * u_pol * X + J_pol * B_pol)
        assert_positive_flint(2 * I_pol + u_pol * S_pol * X + J_pol - L_pol)

    # Unequal slope ranges: kappa > 1, 1 < z < k <= t (a=z-1>0, b=k-z>0, c=t-k>=0).
    a, b, c = w0, w1, w2
    z_var, k_var, t_var = 1 + a, 1 + a + b, 1 + a + b + c
    H_pol = (
        4 * k_var * b * (1 - b) * (t_var - z_var)
        + ((k_var - 1) * (t_var - z_var) + z_var * (t_var - 1)) * (3 * z_var - 2 * k_var) ** 2
        + k_var * t_var**2 * (z_var - 1)
    )
    rem = H_pol - a * (b - c) ** 2 - 2 * a * c * (a - b) ** 2
    assert_positive_flint(rem)
    assert any(exp[3] == 0 for exp in rem.to_dict())  # Survives face c = 0 (t = k)


# ---------------------------------------------------------------------------
# 5. Domain cutoff exponential and polynomial bounds (one:domain Step 2)
# ---------------------------------------------------------------------------

def _exp_bounds(x: Fraction, n: int = 40) -> tuple[Fraction, Fraction]:
    """Exact rational enclosure for exp(x) using degree-n Taylor sum and geometric tail."""
    assert 0 < x < n + 2
    x = Fraction(x)
    term = Fraction(1)
    total = Fraction(1)
    for j in range(1, n + 1):
        term *= x / j
        total += term
    upper = total + term * x / (n + 1) / (1 - x / (n + 2))
    return total, upper


def verify_domain_cutoff() -> None:
    """Certify the rational exponential enclosures and rounded polynomial bound
    for T_*(omega) > 1/100 in Lemma one:domain (Step 2)."""
    t = Fraction(6, 5)
    emit_domain(
        "domain_cutoff",
        ref="one:Tcut",
        t="6/5",
        taylor_degree=40,
        alpha="(0, 1/7)",
    )
    lo_24_5, hi_24_5 = _exp_bounds(4 * t)
    assert 120 < lo_24_5 and hi_24_5 < 122
    assert _exp_bounds(Fraction(72, 35))[0] > Fraction(39, 5)
    u = Fraction(5, 39)
    H_val = (1 - u * u) * Fraction(23, 20) ** 2 - 1 - 2 * u * u
    assert H_val > 0 and H_val * H_val > 4 * u * u * (1 + u * u)
    assert Fraction(120**2, 2) > 80**2
    assert u * Fraction(23, 20) < Fraction(3, 20)
    assert 122 * Fraction(23, 20) < 141
    assert 1 - 2 * u * u / (1 - u * u) - 2 * u > Fraction(7, 10)
    assert Fraction(16, 5) * Fraction(80, 81) - Fraction(9, 5) * Fraction(3, 23) > Fraction(29, 10)
    assert _exp_bounds(2 * t)[0] > 11
    assert 4 * t / (_exp_bounds(5 * t)[0] * (1 - 1 / _exp_bounds(11 * t)[0])) < Fraction(1, 80)
    assert Fraction(1, 141) + Fraction(1, 244) > Fraction(1, 100)

    # Rounded polynomial lower bound on (0, 1/7).
    a = sp.Symbol("a")
    r = sp.Rational
    delta = 4 * a / (1 + a)
    b = (19 - 9 * a) / 20
    m = 2 - delta
    L = sum((48 * a / 5) ** n / sp.factorial(n) for n in range(5))
    E0 = (1 - 1 / L) / delta - b * (1 + m / 11) - r(1, 80)
    F0 = 2 / L + 2 * m * b / 11 + r(6, 80)
    low = r(6, 5) - 25 * a**2 - 106 * a**3 - 732 * a**4 - 723 * a**7
    gap = sp.Poly(sp.cancel(L * (1 + a) ** 2 * ((r(29, 10) - 2 * delta) * E0 - F0) - low), a)
    assert min(sp.Poly(L, a).coeffs()) > 0
    assert min(gap.coeffs()) > 0
    assert max(sp.Poly(sp.diff(low, a), a).coeffs()) < 0
    assert low.subs(a, r(1, 7)) == r(308858, 4117715) > 0


# ---------------------------------------------------------------------------
# 6. Left-wing concavity 3gg'' - 5(g')^2 > 0 (one:leftpower)
# ---------------------------------------------------------------------------

def verify_left_concavity() -> None:
    """Certify 3 g g'' - 5 (g')^2 > 0 on all 24 rectangle corners and 8 strip
    endpoints covering Lemma one:leftpower."""
    ctx = fmpz_mpoly_ctx.get(("m", "A", "B", "C", "x"))
    m, A, B, C, x = ctx.gens()

    def sign_poly(r, s, e, z):
        R_fac = r - s * x
        E_fac = z + e * x
        Q = m * (A - x) * (1 + x) * R_fac * E_fac + (1 + m) * x * (
            (r - A * s) * (1 + x) * E_fac - (z - e) * R_fac * (A - x)
        )
        M_pol = (1 + x) * (A - x) * Q
        d_pol = 2 * M_pol + x * ((1 + x) * (A - x) * Q.derivative(4) + 3 * (1 + 2 * x - A) * Q)
        L_pol = (2 + m) * M_pol + (m + 1) * (1 + 2 * x - A) * x * Q
        return -2 * (1 + m) * d_pol**2 + 3 * L_pol * d_pol + 3 * (1 + m) * x * (
            d_pol.derivative(4) * M_pol - d_pol * M_pol.derivative(4)
        )

    def check_case(params, shape, lo: int, hi: int, mult, tag: str) -> int:
        f = sign_poly(*params)
        steps = [(4, A * x, 1 + x), (1, *shape), (0, hi + lo * m, 100 * (1 + m))]
        faces = (2,) if hi == 200 else (2, 0)
        r, s, e, z = params
        f = transform_flint(
            f,
            steps,
            faces=faces,
            factors=(s, z, x, 1 + x, A - x, 1 + m),
            label=f"left_concavity:{tag}:{lo}_{hi}",
        )
        f = f * mult
        return _assert_positive_face_flint(f, faces)

    S0 = (1 + 2 * m) ** 2
    wider = (3 * m, 2 * (1 + B))
    narrower = ((1 + 3 * (2 - m)) * m, 1 + B)
    J_shape = (7 * m - 4, 5 * (1 + B) ** 2)

    rect_domains = (
        (0, 150, (m, (1 + B) ** 2), wider, (1, S0)),
        (150, 184, J_shape, wider, (1, S0)),
        (184, 200, (1, 2 * (1 + B) ** 2), wider, (1, S0)),
        (184, 195, J_shape, narrower, (1, S0)),
        (195, 200, (3, 2 * (1 + B) ** 2), narrower, (1, S0)),
        (195, 200, J_shape, narrower, (2 * (2 - m), 1)),
    )
    rect_counts = []
    for idx, (lo, hi, shape, max_rho, max_eta) in enumerate(rect_domains):
        for r_i, rho in enumerate(((A, 1), max_rho)):
            for e_i, eta in enumerate(((0, 1), max_eta)):
                cnt = check_case(rho + eta, shape, lo, hi, (1 + 5 * x) ** 4, f"rect{idx}_{r_i}_{e_i}")
                rect_counts.append(cnt)
    assert len(rect_counts) == 24 and min(rect_counts) == 380 and max(rect_counts) == 4760

    expected_strips = [(36620, 52015), (50988, 68544), (53416, 71400), (68485, 94143)]
    for s_idx, ((lo, hi), exp_pair) in enumerate(
        zip(((0, 150), (150, 185), (185, 195), (195, 200)), expected_strips)
    ):
        s_den = 1 + C
        r_num = A * (s_den + C * (1 if hi <= 185 else 4 * (2 - m)))
        if hi == 150:
            I_num, J_den = m, 1
            e_num = (A - m) * r_num
            z_den = s_den * A**2 * (m * A + 2 * m + 1)
            other = (e_num * S0 + z_den, z_den * S0)
        else:
            I_num, J_den = 7 * m - 4, 5
            d_aux = m * (1 + A) ** 2
            e_num = 100 * (A - m) * (s_den + r_num) + (r_num - A * s_den) * d_aux
            z_den = 100 * (s_den * (1 + A) * d_aux + (A - m) * (s_den + r_num)) - A * (r_num - A * s_den) * d_aux
            if hi == 200:
                other = (e_num + 2 * (2 - m) * z_den, z_den)
            else:
                other = (e_num * S0 + 2 * z_den, z_den * S0)
        shape = (I_num * (3 + m) + 2 * J_den * (1 + 2 * m) * B, J_den * (3 + m) * (1 + B))
        mult = (1 + 8 * x) ** 8 if hi == 200 else (1 + 5 * x) ** 4
        pair = tuple(
            check_case((r_num, s_den) + eta, shape, lo, hi, mult, f"strip{s_idx}_{e_i}")
            for e_i, eta in enumerate(((e_num, z_den), other))
        )
        assert pair == exp_pair


# ---------------------------------------------------------------------------
# 7. Right-wing shifted slope convexity (one:rightpower)
# ---------------------------------------------------------------------------

def verify_right_slope_convexity() -> None:
    """Certify the first-derivative numerator identities and positivity of the
    zero and middle Bernstein coefficients for Lemma one:rightpower on both
    regimes B < A_0 and B >= A_0."""
    ctx = fmpz_mpoly_ctx.get(("m", "A", "B", "C", "x"))
    m, A, B, C, x = ctx.gens()
    a0, a1 = 2 * (2 * m + 1), m + 3
    ell, w, n = x - A, 1 + x, 1 + m
    M_num = x**2 * (x - B) * (x - C)
    N_num = x**2 * (x + m * A)
    Z = (
        (B + C + 3 - A) * x**3
        - 2 * (2 * A + B * C + B + C) * x**2
        + (A * B * C + 3 * A * B + 3 * A * C + B * C) * x
        - 2 * A * B * C
    )
    J0 = x**3 + 2 * A * n * x**2 + A * (A * m + m + 3) * x + 2 * A**2 * m
    assert M_num.derivative(4) * ell * w - (w + 3 * ell) * M_num == x * Z
    assert N_num.derivative(4) * ell * w - (3 * w + ell) * N_num == -x * J0

    Y = ell * w**3 - M_num
    # At infinity M tends to 1 and N tends to 0, so H_R' tends to k.
    assert Y.degrees()[4] < (ell * w**3).degrees()[4]
    assert N_num.degrees()[4] < (ell**3 * w).degrees()[4]
    P1 = (3 * m + 4) * ell * w * Z + n * x * ell * w * Z.derivative(4) - n * x * (3 * w + 5 * ell) * Z
    Q1 = (3 * m + 4) * ell * w * J0 + n * x * ell * w * J0.derivative(4) - n * x * (5 * w + 3 * ell) * J0
    poly_endpoint = 5 * n * x**2 * Z**2 + 3 * Y * P1
    poly_mixed = Y * (P1 * J0 - Z * Q1) + (Y * J0 - Z * N_num) * P1

    def check_branch(f, small: bool, name: str) -> int:
        steps = [
            (4, 2 * C + x * (3 + C), 3 + C) if small else (4, B + x, 1),
            (1, B, 1 + A) if small else (1, a0, a1 * (1 + A)),
            (3, m * B + 1 + 2 * m, B - m),
            (2, m * a1 + a0 * B if small else a0 + (1 + 2 * m) * B * a1, (1 + B) * a1),
            (0, 2 * m, 1 + m),
        ]
        faces = () if small else (2,)
        out = transform_flint(
            f,
            steps,
            faces=faces,
            factors=(x, 1 + x, x - A, 1 + m),
            label=f"right_slope:{name}:{'B_lt_A0' if small else 'B_ge_A0'}",
        )
        assert out.degrees()[3] == 0
        return _assert_positive_face_flint(out, faces)

    assert (check_branch(poly_endpoint, True, "endpoint"), check_branch(poly_endpoint, False, "endpoint")) == (
        20867,
        13314,
    )
    assert (check_branch(poly_mixed, True, "mixed"), check_branch(poly_mixed, False, "mixed")) == (
        63215,
        35424,
    )


# ---------------------------------------------------------------------------
# 8. Node above one: mean inequality and 27-region slope comparison (one:aboveres)
# ---------------------------------------------------------------------------

def _sub_field_poly(poly, axis: int, value, label: str):
    """Substitute rational-field element `value` on `axis`, clearing positive denom to full degree."""
    assert min(value.denom.values()) > 0
    emit_domain(label, axis=axis, value=str(value), positive_denominator=str(value.denom))
    deg = poly.degree(axis)
    return sum(
        poly.coeff_wrt(axis, j) * value.numer**j * value.denom ** (deg - j)
        for j in range(deg + 1)
    )


def verify_above_one_mean() -> None:
    """Certify the reciprocal-position mean inequality E >= 0 in Lemma one:aboveres (Step 3)."""
    F, p, a, b, c = sympy_field("p,a,b,c", QQ)
    q, P = p + 1, 2 * p + 3
    ell = a + b
    C_star = 1 + a / q
    K = (q + ell) / p + c
    z = q / (p * (1 + c))
    S0 = (q + 1) * (q + ell) / (q * p * K)
    S = S0 + C_star / K
    # The increasing-density mean in the text exceeds S/2. This identifies b > 0.
    assert 2 * q * S0 / (q + 1) - S == b / (q * K)
    T = z * C_star / K
    V0 = z * (C_star - 1) - T * (K * (S - z) - 1)
    u = 1 + (S - T - 1) * z * (C_star - 1) / V0
    E_expr = 1 - 4 * p * u * K * T * (P + (P - q * (u + S)) * K) / P**2
    sq_root = q * (1 + a - c * p) * (2 * a**2 + a * c * p * P + 2 * a * p + a - q)

    assert min(V0.denom.values()) > 0
    emit_domain(
        "above_one_mean",
        ref="one:aboveres",
        source="one:Vsign",
        variables=["p", "a", "b", "c"],
        positive_denominator=str(V0.denom),
        condition="D_E = (P * N_V)^2, V0 > 0 on physical shell",
    )
    assert E_expr.denom == (P.numer * V0.numer) ** 2
    assert E_expr.numer.coeff_wrt(2, 0) == sq_root.numer**2

    cap = (q + ell) / (p * (q + (q + 1) * ell))
    expanded = _sub_field_poly(E_expr.numer, 3, cap * c / (1 + c), "above_one_mean:c_sub")
    assert E_expr.numer.degree(3) % 2 == 0
    remainder = expanded - expanded.coeff_wrt(2, 0)
    for t_sub, expected_count, tag in (
        (a / (2 * (1 + a)), 2921, "above_one_mean:a_lt_half"),
        ((1 + a) / 2, 2195, "above_one_mean:a_ge_half"),
    ):
        H = _sub_field_poly(remainder, 1, t_sub, tag)
        assert len(H) == expected_count and min(H.values()) > 0


def verify_above_one_slopes() -> None:
    """Certify the reciprocal-distance elimination identity and the 27-region
    slope comparison (Ar + B)(I + rJ) >= r(z - t)H in Lemma one:aboveres (Step 5)."""
    F, p, a, b, c = sympy_field("p,a,b,c", QQ)
    q = p + 1

    # Elimination identity for 0 < r < (1 + p*t)/(1 + p*(1 - t)).
    t_id, z_id, r_id = a, b, c
    A_id = t_id * (1 + p * z_id)
    B_id = z_id * (1 + p * t_id)
    h_id = (z_id - t_id) / (A_id * r_id + B_id)
    lx = 2 - 1 / t_id + (1 + p * (1 - t_id)) * h_id * r_id / t_id
    ly = 2 - 1 / z_id - (1 + p * (1 - z_id)) * h_id / z_id
    assert ly * B_id - lx * (B_id + p * (z_id - t_id)) == (
        q * (z_id - t_id) * h_id * (1 + p * t_id - r_id * (1 + p * (1 - t_id))) / t_id
    )

    def check_region(t_val, z_val, low: bool, idx: int) -> int:
        r_val = (1 + p * t_val) / ((1 + p * (1 - t_val)) * (1 + c))
        A_val = t_val * (1 + p * z_val)
        B_val = z_val * (1 + p * t_val)
        I_val = (1 - 3 * t_val / 2) ** 2
        J_val = (1 - 3 * z_val / 2) ** 2 if low else z_val / 4
        H_val = (z_val - t_val) * (1 + p * (2 - z_val - t_val)) if low else (1 - t_val) * (1 + p * (1 - t_val))
        for arg in (t_val, z_val, r_val):
            assert min(arg.denom.values()) > 0
        emit_domain(
            f"above_one_slopes:region_{idx}",
            ref="one:lowrule",
            variables=["p", "a", "b", "c"],
            t=str(t_val),
            z=str(z_val),
            r=str(r_val),
        )
        diff = (A_val * r_val + B_val) * (I_val + r_val * J_val) - r_val * (z_val - t_val) * H_val
        assert min(diff.numer.values()) > 0 and min(diff.denom.values()) > 0
        return len(diff.numer)

    two_thirds = F(2) / 3
    counts = []
    # Region 0: triangle 0 < t < z < 2/3.
    counts.append(check_region(two_thirds * a / (1 + a + b), two_thirds * (a + b) / (1 + a + b), True, 0))
    # Regions 1..16: 4 x 4 grid on [0, 3/5] x [2/3, 1].
    for j in range(4):
        t_v = (j + (1 + j) * a) / (1 + a) * 3 / 20
        for h_i in range(4):
            z_v = (8 + h_i + (9 + h_i) * b) / (1 + b) / 12
            counts.append(check_region(t_v, z_v, True, len(counts)))
    # Region 17: [2/3, 1] x [1, infinity).
    counts.append(check_region((two_thirds + a) / (1 + a), 1 + b, False, len(counts)))
    # Regions 18..26: 3 x 3 grid on [0, 2/3] x [1, infinity).
    for t_v in (a / (4 * (1 + a)), (1 + 2 * a) / (4 * (1 + a)), (3 + 4 * a) / (6 * (1 + a))):
        for z_v in (1 + b / (2 + 2 * b), 2 - 1 / (2 + 2 * b), 2 + b):
            counts.append(check_region(t_v, z_v, False, len(counts)))

    assert len(counts) == 27 and sum(counts) == 6748


def run_all() -> None:
    """Execute all exact certificates for Section 7."""
    verify_chart_identities()
    verify_small_positive_slope()
    verify_shell_means()
    verify_negative_index_slopes()
    verify_domain_cutoff()
    verify_left_concavity()
    verify_right_slope_convexity()
    verify_above_one_mean()
    verify_above_one_slopes()
    print(
        "PASS cert_07_one_direction: identities, small-index slopes, 6 shell means, "
        "5-triangle negative slopes, T_* cutoff, 24+8 left-concavity domains, "
        "4 right-slope convexity domains, above-one mean & 27 slope regions."
    )


if __name__ == "__main__":
    run_all()
