"""
Zero-float rigorous verification of the complete resolution of the
Baricz-Ponnusamy (2013, Proc. AMS 141, 523-532) conjecture and Theorem 2
on convexity and log-convexity of nu |-> P_nu(u) = I_nu(u) K_nu(u).

AST zero-float guarantee:
  - 0 floating-point literals
  - 0 float() calls
  - 0 math / numpy imports
All computations use exact integers/rationals (fractions.Fraction) and
rigorous arbitrary-precision ball arithmetic (flint.arb, flint.arb_series).
"""

from fractions import Fraction
import time
import flint
from flint import arb, arb_series

flint.ctx.dps = 50


# ---------------------------------------------------------------------------
# Stage 0: Rigorous enclosures of fundamental Bessel constants j_{0,1}, C_1
# ---------------------------------------------------------------------------

def enclose_bessel_constants():
    """
    Certify:
      - j_{0,1}: first positive zero of J_0(z), via sign change + bisection.
      - J_1(j_{0,1}): Bessel J_1 at j_{0,1}.
      - C_1 = sqrt(j_{0,1} * (J_1(j_{0,1})^2 + Y_1(j_{0,1})^2)): Nicholson
        constant giving |J_1(z)| <= C_1 / sqrt(z) for all z >= j_{0,1}.
      - M_0 = sqrt(2 / (pi * j_{0,1})): global upper bound on |J_0(z)| for
        z >= j_{0,1}, since z*(J_0(z)^2 + Y_0(z)^2) < 2/pi for all z > 0.
    """
    lo = arb(240) / arb(100)
    hi = arb(241) / arb(100)
    assert lo.bessel_j(arb(0)) > 0
    assert hi.bessel_j(arb(0)) < 0
    for _ in range(140):
        mid = (lo + hi) / arb(2)
        val = mid.bessel_j(arb(0))
        if val > 0:
            lo = mid
        elif val < 0:
            hi = mid
        else:
            break
    j01 = lo.union(hi)
    j1_j01 = j01.bessel_j(arb(1))
    y1_j01 = j01.bessel_y(arb(1))
    c1 = (j01 * (j1_j01 * j1_j01 + y1_j01 * y1_j01)).sqrt()
    m0 = (arb(2) / (arb.pi() * j01)).sqrt()
    assert j01 > arb(24048) / arb(10000)
    assert j01 < arb(24049) / arb(10000)
    assert j1_j01 > arb(519) / arb(1000)
    assert c1 < arb(83) / arb(100)
    assert m0 < arb(52) / arb(100)
    return j01, j1_j01, c1, m0


# ---------------------------------------------------------------------------
# Stage 1: Exact refutations of Baricz-Ponnusamy Theorem 2 (eq. (3.1))
#          and Conjecture on (-1, infinity)
# ---------------------------------------------------------------------------

def _fact_int(n):
    res = 1
    for k in range(2, n + 1):
        res *= k
    return res


def verify_refutations():
    """
    1. Closed-form counterexample at nu = 1/2, u = 1:
         P_{-1/2}(1) + P_{3/2}(1) - 2*P_{1/2}(1) = (7*e^{-2} - 1)/2 < 0.
    2. Exact threshold u_disc(1/2): unique positive root of e^{2u} = 1 + 2u + 4u^2.
    3. Integer-order counterexamples to Theorem 2 (eq. (3.1)):
         nu = 1, u = 2  and  nu = 2, u = 5.
    4. Exact refutation of midpoint log-convexity on (-1, infinity) at u = 1:
         P_{-1}(1) * P_1(1) - P_0(1)^2 < 0.
    """
    # 1. Exact rational proof that e^2 > 7:
    #    sum_{k=0}^5 2^k / k! = 1 + 2 + 2 + 4/3 + 2/3 + 4/15 = 109/15 > 7
    s_e2 = sum(Fraction(2**k, _fact_int(k)) for k in range(6))
    assert s_e2 == Fraction(109, 15)
    assert s_e2 > Fraction(7, 1)

    def P_val(nu_v, u_v):
        return u_v.bessel_i(nu_v) * u_v.bessel_k(nu_v)

    u1 = arb(1)
    diff_half = (
        P_val(arb(-1) / arb(2), u1)
        + P_val(arb(3) / arb(2), u1)
        - arb(2) * P_val(arb(1) / arb(2), u1)
    )
    closed_half = (arb(7) * (arb(-2)).exp() - arb(1)) / arb(2)
    assert abs(diff_half - closed_half) < arb(1) / arb(10**40)
    assert diff_half < 0

    # 2. Enclose u_disc(1/2), unique positive root of f(u) = e^{2u} - (1 + 2u + 4u^2)
    def f_disc(u_v):
        return (arb(2) * u_v).exp() - (arb(1) + arb(2) * u_v + arb(4) * u_v * u_v)

    lo_d, hi_d = arb(89) / arb(100), arb(90) / arb(100)
    assert f_disc(lo_d) < 0 and f_disc(hi_d) > 0
    for _ in range(130):
        mid = (lo_d + hi_d) / arb(2)
        if f_disc(mid) < 0:
            lo_d = mid
        else:
            hi_d = mid
    u_disc_half = lo_d.union(hi_d)

    # 3. Integer-order counterexamples to Baricz-Ponnusamy Theorem 2:
    diff_nu1_u2 = P_val(arb(0), arb(2)) + P_val(arb(2), arb(2)) - arb(2) * P_val(arb(1), arb(2))
    assert diff_nu1_u2 < arb(-1) / arb(100)

    diff_nu2_u5 = P_val(arb(1), arb(5)) + P_val(arb(3), arb(5)) - arb(2) * P_val(arb(2), arb(5))
    assert diff_nu2_u5 < arb(-1) / arb(1000)

    # 4. Midpoint failure on (-1, infinity) at u = 1: P_1(1) < P_0(1)
    p0_1 = P_val(arb(0), u1)
    p1_1 = P_val(arb(1), u1)
    assert p1_1 < p0_1
    assert p1_1 * p1_1 - p0_1 * p0_1 < 0

    return {
        "diff_half_u1": diff_half,
        "u_disc_half": u_disc_half,
        "diff_nu1_u2": diff_nu1_u2,
        "diff_nu2_u5": diff_nu2_u5,
    }


# ---------------------------------------------------------------------------
# Stage 2: Global No-IBP Dixon-Ferrar Cone (K = 2*nu*asinh(j01/(2u)) >= 6)
# ---------------------------------------------------------------------------

def verify_no_ibp_cone(j01, m0):
    """
    Certify the No-IBP global log-convexity theorem:
    With z_0 = 1, c_0 = 1 - z_0^2/4 = 3/4, r_0 = z_0 / j_{0,1}, for every
    K >= K_0 = 6 (where K = 2*nu*asinh(j_{0,1}/(2u)) and L = 2*nu*asinh(1/(2u))
    >= r_0 * K):
      lhs(K) = c_0^2 * (1 - (L_0^2 + 2)*e^{-L_0} + e^{-2*L_0})  (increasing in K)
      rhs(K) = M_0 * e^{-K} * (K^2 + 4K + 6) + M_0^2 * e^{-2K} * (2K^2 + 4K + 3)
                                                                (decreasing in K)
    """
    k0 = arb(6)
    c0 = arb(3) / arb(4)
    l0 = k0 / j01
    lhs = (c0 * c0) * (arb(1) - (l0 * l0 + arb(2)) * (-l0).exp() + (arb(-2) * l0).exp())
    rhs = (
        m0 * (-k0).exp() * (k0 * k0 + arb(4) * k0 + arb(6))
        + (m0 * m0) * (arb(-2) * k0).exp() * (arb(2) * k0 * k0 + arb(4) * k0 + arb(3))
    )
    assert lhs > rhs
    assert lhs - rhs > arb(9) / arb(100)
    assert arb(6) / j01 < arb(5) / arb(2)
    return lhs, rhs


# ---------------------------------------------------------------------------
# Stage 3: Elementary Rational Proof of Phi_0(u) < 0 for ALL u >= 3
# ---------------------------------------------------------------------------

def verify_large_u_rational():
    """
    Verify every exact rational inequality in the elementary proof that
    Phi_0(u) < Psi_0(u) < 0 for ALL u >= 3:
      1. Lemma A(A4) polynomial: (1+S)*P(S)^2 - 64 has all positive coeffs in S >= 0,
         where P(S) = 196*S^3 + (110/3)*S^2 - 4*S + 8.
      2. Exponential-to-rational bounds for u >= 3.
      3. Pure rational upper bound R(u) at u = 3 + v (v >= 0): numerator has
         ALL strictly negative exact integer coefficients.
    """
    # 1. Exact rational check of (1+S)*P(S)^2 - 64
    p_coeffs = [Fraction(8), Fraction(-4), Fraction(110, 3), Fraction(196)]
    p2 = [Fraction(0)] * 7
    for i, ci in enumerate(p_coeffs):
        for j, cj in enumerate(p_coeffs):
            p2[i + j] += ci * cj
    q_poly = [Fraction(0)] * 8
    for i, c in enumerate(p2):
        q_poly[i] += c
        q_poly[i + 1] += c
    q_poly[0] -= Fraction(64)
    assert q_poly[0] == 0 and q_poly[1] == 0
    for deg in range(2, 8):
        assert q_poly[deg] > 0

    # 2. Certified transcendental constants via arb:
    val_72 = (arb(7) / arb(2)) ** 7 * arb(-7).exp()
    assert val_72 < arb(6)
    assert (arb(3) * arb.pi()).sqrt() < arb(16) / arb(5)

    # For u >= 3, d/du (u^4 e^{-2u}) = 2 u^3 (2 - u) e^{-2u} < 0,
    # so u^4 e^{-2u} <= 81 * e^{-6} < 21/100 for all u >= 3.
    val_e6 = arb(81) * arb(-6).exp()
    assert val_e6 < arb(21) / arb(100)

    assert Fraction(11, 3) + Fraction(8, 9) + Fraction(5, 54) == Fraction(251, 54)
    assert Fraction(251, 54) < Fraction(5, 1)
    c_t2_tail = arb(5) * (arb(2) / arb.pi()).sqrt() * (arb(21) / arb(100)) / (arb(3) * arb(3).sqrt())
    assert c_t2_tail < arb(1) / arb(5)

    c_t3_num = arb(2) * (arb(2) * arb.pi()).sqrt() * (arb(21) / arb(100)) / (arb(3) * arb(3).sqrt())
    assert c_t3_num < arb(3) / arb(10)
    c_t3_den = arb(1) - (arb(21) / arb(100)) / (arb(81) * (arb(6) * arb.pi()).sqrt())
    assert c_t3_den > arb(9) / arb(10)
    assert Fraction(3, 10) / Fraction(9, 10) == Fraction(1, 3)

    # 3. Exact polynomial check of R(u) at u = 3 + v:
    def poly_mul(a, b):
        out = [Fraction(0)] * (len(a) + len(b) - 1)
        for i, ca in enumerate(a):
            for j, cb in enumerate(b):
                out[i + j] += ca * cb
        return out

    def poly_add(a, b):
        n = max(len(a), len(b))
        return [
            (a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0))
            for i in range(n)
        ]

    def poly_scale(a, s):
        return [c * s for c in a]

    p_8u_m1 = [Fraction(-1), Fraction(8)]
    p_den2 = [Fraction(128), Fraction(15), Fraction(5), Fraction(40)]
    p_t1_n = [Fraction(15), Fraction(-10), Fraction(16)]
    p_t2_n = [Fraction(-8), Fraction(25), Fraction(40)]

    term1 = poly_mul([Fraction(0), Fraction(3)], poly_mul(p_t1_n, p_den2))
    term2 = poly_mul([Fraction(0), Fraction(0), Fraction(0), Fraction(-6)], poly_mul(p_8u_m1, p_t2_n))
    term3 = poly_scale(poly_mul(p_8u_m1, p_den2), Fraction(2))
    n_u = poly_add(poly_add(term1, term2), term3)

    n_v = [Fraction(0)] * len(n_u)
    for k, ck in enumerate(n_u):
        p_pow = [Fraction(1)]
        for _ in range(k):
            p_pow = poly_mul(p_pow, [Fraction(3), Fraction(1)])
        n_v = poly_add(n_v, poly_scale(p_pow, ck))

    while len(n_v) > 1 and n_v[-1] == 0:
        n_v.pop()
    assert len(n_v) == 6
    assert all(c < 0 for c in n_v)
    return n_v


# ---------------------------------------------------------------------------
# Stage 4: Continuous 1D QUAD-IBP Verification on u in (0, 1/500], ALL nu >= 0
# ---------------------------------------------------------------------------

def _int_sk_exp(k, a, s0):
    """Rigorous enclosure of int_0^{s0} s^k e^{-a s} ds for k in {0, 1, 2}."""
    if abs(a * s0) <= arb(1):
        z = -a * s0
        total = arb(0)
        term = arb(1)
        n_terms = 35
        for n in range(n_terms):
            total += term / arb(k + 1 + n)
            term = term * z / arb(n + 1)
        rem_mag = abs(term) * arb(3) / arb(k + 1 + n_terms)
        return (s0 ** (k + 1)) * (total + arb(0, rem_mag.upper()))
    e = (-a * s0).exp()
    if k == 0:
        return (arb(1) - e) / a
    if k == 1:
        return (arb(1) - (arb(1) + a * s0) * e) / (a * a)
    if k == 2:
        return (arb(2) - (arb(2) + arb(2) * a * s0 + (a * s0) ** 2) * e) / (a * a * a)
    raise ValueError(k)


def _int_tail_weight(k, l_val, s0, t1m):
    """Compute e^{-L s0} * int_0^{s0} (s0 - r)^k e^{-(2*t1m - L) r} dr."""
    b = arb(2) * t1m - l_val
    e_ls0 = (-l_val * s0).exp()
    i0 = _int_sk_exp(0, b, s0)
    if k == 0:
        return e_ls0 * i0
    i1 = _int_sk_exp(1, b, s0)
    if k == 1:
        return e_ls0 * (s0 * i0 - i1)
    i2 = _int_sk_exp(2, b, s0)
    if k == 2:
        return e_ls0 * (s0 * s0 * i0 - arb(2) * s0 * i1 + i2)
    raise ValueError(k)


def verify_small_u_quad_ibp(j01, j1_j01, c1, u0=arb(1) / arb(500)):
    """
    Certify d^2/dnu^2 log P_nu(u) > 0 for ALL u in (0, 1/500] and ALL nu >= 0
    with L = 2*nu*t_1 in [0, 6] (L >= 6 is covered by Stage 2 No-IBP!).
    Uses exact rational s_0 = 487/500 < 1 - log(j01/2)/t_{1,min}.
    """
    t1_min = (j01 / (arb(2) * u0)).asinh()
    s0_exact = arb(1) - (j01 / arb(2)).log() / t1_min
    s0 = arb(487) / arb(500)
    assert s0 < s0_exact
    c_s0 = (j01 * j01 / arb(4)) * (arb(-2) * t1_min * (arb(1) - s0)).exp()
    assert c_s0 < arb(1)
    coth_2t1 = (arb(2) * t1_min).cosh() / (arb(2) * t1_min).sinh()
    a_min = arb(3) / arb(2)
    c1_over_j01_32 = c1 / (j01 * j01.sqrt())
    j1_over_j01 = j1_j01 / j01

    def r_tot_bound(k, l_val):
        e_l = (-l_val).exp()
        bdy = j1_over_j01 / t1_min
        pref = c1_over_j01_32 * ((arb(k) + l_val) / t1_min + arb(2) * coth_2t1) / t1_min
        if k == 0:
            s_int = arb(1) / a_min
        elif k == 1:
            s_int = arb(1) / a_min + arb(1) / (a_min * a_min * t1_min)
        else:
            s_int = (
                arb(1) / a_min
                + arb(2) / (a_min * a_min * t1_min)
                + arb(2) / (a_min * a_min * a_min * t1_min * t1_min)
            )
        return e_l * (bdy + pref * s_int)

    def margin_quad_ibp(l_val):
        m0_hat = _int_sk_exp(0, l_val, s0) - c_s0 * _int_tail_weight(0, l_val, s0, t1_min)
        m1_hat = _int_sk_exp(1, l_val, s0) - c_s0 * _int_tail_weight(1, l_val, s0, t1_min)
        m2_hat = _int_sk_exp(2, l_val, s0) - c_s0 * _int_tail_weight(2, l_val, s0, t1_min)
        d_main = m0_hat * m2_hat - m1_hat * m1_hat

        e0 = _int_sk_exp(0, l_val, arb(1))
        e1 = _int_sk_exp(1, l_val, arb(1))
        e2 = _int_sk_exp(2, l_val, arb(1))
        q0 = e0 - arb(2) * e1 + e2
        q1 = arb(2) * (e0 - e1)
        q2 = e0

        e_l = (-l_val).exp()
        bdy_cross = q0 * e_l * j1_over_j01 / t1_min

        rate_hi = l_val / t1_min + arb(2) * coth_2t1
        ix0 = arb(1) / a_min
        ix1 = arb(1) / (a_min * a_min)
        ix2 = arb(2) / (a_min * a_min * a_min)
        int_q = q0 * ix0 + (q1 / t1_min) * ix1 + (q2 / (t1_min * t1_min)) * ix2
        int_qp = (q1 / t1_min) * ix0 + (arb(2) * q2 / (t1_min * t1_min)) * ix1
        int_cross = e_l * c1_over_j01_32 / t1_min * (rate_hi * int_q + int_qp)

        r0 = r_tot_bound(0, l_val)
        r1 = r_tot_bound(1, l_val)
        r2 = r_tot_bound(2, l_val)
        quad_tail = r0 * r2 + r1 * r1

        return d_main - bdy_cross - int_cross - quad_tail

    stack = [(arb(0), arb(6))]
    boxes = 0
    min_margin = arb(100)
    min_rel_margin = arb(100)
    while stack:
        a_l, b_l = stack.pop()
        l_box = a_l.union(b_l)
        m = margin_quad_ibp(l_box)
        if m > 0:
            boxes += 1
            if m.lower() < min_margin:
                min_margin = m.lower()
            m0_h = _int_sk_exp(0, l_box, s0) - c_s0 * _int_tail_weight(0, l_box, s0, t1_min)
            m1_h = _int_sk_exp(1, l_box, s0) - c_s0 * _int_tail_weight(1, l_box, s0, t1_min)
            m2_h = _int_sk_exp(2, l_box, s0) - c_s0 * _int_tail_weight(2, l_box, s0, t1_min)
            d_m = m0_h * m2_h - m1_h * m1_h
            rel = (m / d_m).lower()
            if rel < min_rel_margin:
                min_rel_margin = rel
        else:
            assert (b_l - a_l) >= arb(1) / arb(10000), f"QUAD-IBP failed on [{a_l}, {b_l}]"
            mid = (a_l + b_l) / arb(2)
            stack.append((mid, b_l))
            stack.append((a_l, mid))
    assert min_rel_margin > 0
    return boxes, min_margin, min_rel_margin


# ---------------------------------------------------------------------------
# Unified Analytic Power-Series Engine for P_nu(u) & u * d/du P_nu(u)
# ---------------------------------------------------------------------------

def _nearest_nonneg_int(x):
    for n in range(10):
        if abs(x - arb(n)) <= arb(1) / arb(2):
            return n
    return 10


def _S_and_Su_point_nu(nu_pt, u_b, k_terms, prec):
    """
    Rigorous Taylor jet in d = nu - nu_pt of
      S(nu, u) = sum_{k=0}^inf (u/2)^{2k} / (k! * Gamma(nu + k + 1))
    and u * d/du S(nu, u) = sum_{k=1}^inf 2k (u/2)^{2k} / (k! * Gamma(nu + k + 1)),
    with rigorous Weierstrass-product + Cauchy tail enclosure on |d| <= 1/2.
    Requires x_min = nu_pt + k_terms + 1/2 >= 2 (where Gamma is strictly increasing)
    and geometric ratio q_u < 1/2.
    """
    flint.ctx.cap = prec
    nu_s = arb_series([nu_pt, arb(1)])
    u2_2 = (u_b / arb(2)) ** 2
    s_ser = arb_series([arb(0)])
    su_ser = arb_series([arb(0)])
    pow_u = arb(1)
    fact = arb(1)
    for k in range(k_terms):
        if k > 0:
            pow_u *= u2_2
            fact *= arb(k)
        term = (nu_s + arb(k + 1)).rgamma() * (pow_u / fact)
        s_ser += term
        if k > 0:
            su_ser += term * arb(2 * k)

    x_min = (nu_pt + arb(k_terms) + arb(1) / arb(2)).lower()
    assert x_min >= arb(2)
    u_hi = u_b.upper()
    q_tail = ((u_hi / arb(2)) ** 2) / (arb(k_terms + 1) * x_min)
    assert q_tail < arb(1) / arb(2)
    first_term = arb(2) * ((u_hi / arb(2)) ** (2 * k_terms)) / (arb(k_terms).fac() * x_min.gamma())
    m_tail = first_term / (arb(1) - q_tail)
    q_u = q_tail * (arb(1) + arb(1) / arb(k_terms))
    assert q_u < arb(1) / arb(2)
    m_tail_u = (arb(2 * k_terms) * first_term) / (arb(1) - q_u)

    s_out = arb_series([s_ser[j] + arb(0, (m_tail * (arb(2) ** j)).upper()) for j in range(prec)])
    su_out = arb_series([su_ser[j] + arb(0, (m_tail_u * (arb(2) ** j)).upper()) for j in range(prec)])
    return s_out, su_out


def P_and_uPu_at_point_nu(nu_pt, u_b, d_order=14, k_terms=12):
    """
    Rigorous Taylor jet in d = nu - nu_pt (degree <= d_order) of
    P_nu(u) = I_nu(u) K_nu(u) and Q_nu(u) = u * d/du P_nu(u),
    using exact integer removable-singularity cancellation when nu_pt is an integer.
    """
    n_near = _nearest_nonneg_int(nu_pt)
    if abs(nu_pt - arb(n_near)) < arb(1) / arb(10**12):
        prec = d_order + 2
        flint.ctx.cap = prec
        d = arb_series([arb(0), arb(1)])
        sp_s, spu_s = _S_and_Su_point_nu(arb(n_near), u_b, k_terms, prec)
        sm_r, smu_r = _S_and_Su_point_nu(arb(-n_near), u_b, k_terms + n_near + 2, prec)
        sm_s = arb_series([sm_r[j] * arb((-1) ** j) for j in range(prec)])
        smu_s = arb_series([smu_r[j] * arb((-1) ** j) for j in range(prec)])
        lu2 = (u_b / arb(2)).log()
        u2_2nu = ((u_b / arb(2)) ** (2 * n_near)) * (arb(2) * d * lu2).exp()
        sgn = arb((-1) ** n_near)
        num = (sp_s * sm_s - u2_2nu * sp_s * sp_s) * sgn
        numu = (
            spu_s * sm_s
            + sp_s * smu_s
            - u2_2nu * (arb(2) * (d + arb(n_near)) * sp_s * sp_s + arb(2) * sp_s * spu_s)
        ) * sgn
        assert num[0].contains(arb(0)) and numu[0].contains(arb(0))
        den = (d * arb.pi()).sin() * arb(2) / arb.pi()
        flint.ctx.cap = d_order + 1
        den_sh = arb_series([den[j] for j in range(1, prec)])
        p_s = arb_series([num[j] for j in range(1, prec)]) / den_sh
        upu_s = arb_series([numu[j] for j in range(1, prec)]) / den_sh
        return p_s, upu_s

    prec = d_order + 1
    flint.ctx.cap = prec
    d = arb_series([arb(0), arb(1)])
    sp_s, spu_s = _S_and_Su_point_nu(nu_pt, u_b, k_terms, prec)
    sm_r, smu_r = _S_and_Su_point_nu(-nu_pt, u_b, k_terms + n_near + 3, prec)
    sm_s = arb_series([sm_r[j] * arb((-1) ** j) for j in range(prec)])
    smu_s = arb_series([smu_r[j] * arb((-1) ** j) for j in range(prec)])
    lu2 = (u_b / arb(2)).log()
    u2_2nu = ((u_b / arb(2)) ** (arb(2) * nu_pt)) * (arb(2) * d * lu2).exp()
    sin_s = (arb_series([nu_pt, arb(1)]) * arb.pi()).sin()
    fac = arb.pi() / (arb(2) * sin_s)
    p_s = (sp_s * sm_s - u2_2nu * sp_s * sp_s) * fac
    upu_s = (
        spu_s * sm_s
        + sp_s * smu_s
        - u2_2nu * (arb(2) * (d + nu_pt) * sp_s * sp_s + arb(2) * sp_s * spu_s)
    ) * fac
    return p_s, upu_s


def _M_and_Mu_circle(nu_pt, r0, u_b):
    """
    Rigorous real Schlafli/Macdonald majorants on |z| <= r0 around nu_pt:
      |P_{nu_pt + z}(u)| <= M,   |u * d/du P_{nu_pt + z}(u)| <= M_u
    for all u in u_b.
    """
    u_lo = u_b.lower()
    u_hi = u_b.upper()
    ch = (arb.pi() * r0).cosh()
    i0_hi = u_hi.bessel_i(arb(0))

    def i_maj(wc):
        return ch * (i0_hi + (arb(2) / arb.pi()) * u_lo.bessel_k(abs(r0 - wc)))

    def k_maj(wc):
        return u_lo.bessel_k(abs(wc) + r0)

    m_i = i_maj(nu_pt)
    m_k = k_maj(nu_pt)
    m_p = m_i * m_k
    m_ui = (u_hi / arb(2)) * (i_maj(nu_pt - arb(1)) + i_maj(nu_pt + arb(1)))
    m_uk = (u_hi / arb(2)) * (k_maj(nu_pt - arb(1)) + k_maj(nu_pt + arb(1)))
    m_u = m_ui * m_k + m_i * m_uk
    return m_p, m_u


# ---------------------------------------------------------------------------
# Stage 5: 1D FLINT/Arb Certification of Phi_0(u) and Psi_0(u) on [1/500, 3]
# ---------------------------------------------------------------------------

def _eval_phi0_psi0(u_b, k_terms=22):
    """Return (Phi_0, u*Phi_0', Psi_0, u*Psi_0') on interval u_b, or None if p0 <= 0."""
    p_s, q_s = P_and_uPu_at_point_nu(arb(0), u_b, d_order=3, k_terms=k_terms)
    p0, p1, p2 = p_s[0], p_s[1], arb(2) * p_s[2]
    q0, q1, q2 = q_s[0], q_s[1], arb(2) * q_s[2]
    if not (p0 > 0):
        return None
    phi0 = (p0 * p2 - p1 * p1) / (p0 * p0)
    uphi0_p = (q2 * p0 * p0 - arb(2) * q1 * p1 * p0 - q0 * p2 * p0 + arb(2) * q0 * p1 * p1) / (p0 * p0 * p0)
    psi0 = p2 / p0
    upsi0_p = (q2 * p0 - q0 * p2) / (p0 * p0)
    return phi0, uphi0_p, psi0, upsi0_p


def _cert_1d_sign(u_a, u_b, func_idx, sign, k_terms=22, max_boxes=10000):
    """
    Certify sign * f(u) > 0 on [u_a, u_b], where
      func_idx = 0 -> Phi_0, 1 -> u*Phi_0', 2 -> Psi_0, 3 -> u*Psi_0'.
    Uses centered mean-value enclosure in log(u) when func_idx in {0, 2}
    (since u*f'(u) is available directly from the same jet), plus log-midpoint
    subdivision.
    """
    stack = [(u_a, u_b)]
    boxes = 0
    while stack:
        a_u, b_u = stack.pop()
        boxes += 1
        assert boxes <= max_boxes, f"1D cert exceeded max_boxes at [{a_u}, {b_u}]"
        vals = _eval_phi0_psi0(a_u.union(b_u), k_terms=k_terms)
        if vals is not None:
            v = vals[func_idx] * arb(sign)
            if v > 0:
                continue
            if func_idx in (0, 2):
                u_m = (a_u * b_u).sqrt().mid()
                vals_m = _eval_phi0_psi0(u_m, k_terms=k_terms)
                if vals_m is not None:
                    r_lu = abs(b_u.log() - u_m.log()).max(abs(u_m.log() - a_u.log()))
                    deriv_box = vals[func_idx + 1]
                    v_cent = (vals_m[func_idx] + arb(0, (abs(deriv_box) * r_lu).upper())) * arb(sign)
                    if v_cent > 0:
                        continue
        m_u = (a_u * b_u).sqrt()
        stack.append((m_u, b_u))
        stack.append((a_u, m_u))
    return boxes


def verify_1d_thresholds(u0=arb(1) / arb(500), u_hi_1d=arb(3)):
    """
    Certify exact unique positive roots u_* of Phi_0(u) and u_conv of Psi_0(u)
    on [1/500, 3] (and hence on (0, infinity) combined with Stages 3 and 4).
    """
    lo, hi = arb(34) / arb(100), arb(35) / arb(100)
    assert _eval_phi0_psi0(lo)[0] > 0 and _eval_phi0_psi0(hi)[0] < 0
    for _ in range(130):
        mid = (lo + hi) / arb(2)
        if _eval_phi0_psi0(mid)[0] > 0:
            lo = mid
        else:
            hi = mid
    u_star = lo.union(hi)
    eps = arb(1) / arb(100)
    b_phi_pos = _cert_1d_sign(u0, u_star.lower() - eps, 0, 1)
    b_phi_mon = _cert_1d_sign(u_star.lower() - eps, u_star.upper() + eps, 1, -1)
    b_phi_neg = _cert_1d_sign(u_star.upper() + eps, u_hi_1d, 0, -1)

    lo_c, hi_c = arb(63) / arb(100), arb(64) / arb(100)
    assert _eval_phi0_psi0(lo_c)[2] > 0 and _eval_phi0_psi0(hi_c)[2] < 0
    for _ in range(130):
        mid = (lo_c + hi_c) / arb(2)
        if _eval_phi0_psi0(mid)[2] > 0:
            lo_c = mid
        else:
            hi_c = mid
    u_conv = lo_c.union(hi_c)
    b_psi_pos = _cert_1d_sign(u0, u_conv.lower() - eps, 2, 1)
    b_psi_mon = _cert_1d_sign(u_conv.lower() - eps, u_conv.upper() + eps, 3, -1)
    b_psi_neg = _cert_1d_sign(u_conv.upper() + eps, u_hi_1d, 2, -1)

    return {
        "u_star": u_star,
        "u_conv": u_conv,
        "phi_boxes": (b_phi_pos, b_phi_mon, b_phi_neg),
        "psi_boxes": (b_psi_pos, b_psi_mon, b_psi_neg),
    }


# ---------------------------------------------------------------------------
# Stage 6: 2D FLINT/Arb Certification of [1/500, u_*] x [0, 8/5]
# ---------------------------------------------------------------------------

def _eval_centered_box(a, b, c, d, target_idx=0, d_order=14, k_terms=12, r0=arb(9) / arb(20)):
    """
    Fully centered (in both log(u) and nu) rigorous enclosure of d^2/dnu^2 log P_nu(u)
    (target_idx=0) or d^3/dnu^3 log P_nu(u) (target_idx=1) on [a, b] x [c, d].
    """
    v_m = ((c + d) / arb(2)).mid()
    n_near = _nearest_nonneg_int(v_m)
    if (
        abs(v_m - arb(n_near)) < arb(3) / arb(25)
        and abs(c - arb(n_near)) < r0 / arb(3)
        and abs(d - arb(n_near)) < r0 / arb(3)
    ):
        nu_pt = arb(n_near)
    else:
        nu_pt = v_m

    d_ball = (c - nu_pt).union(d - nu_pt)
    r_val = abs(d_ball).upper()
    if not (r_val < r0 / arb(2)):
        return None
    u_b = a.union(b)
    p_s, upu_s = P_and_uPu_at_point_nu(nu_pt, u_b, d_order=d_order, k_terms=k_terms)
    m_p, m_u = _M_and_Mu_circle(nu_pt, r0, u_b)
    q_val = r_val / r0
    cs = [p_s[j] for j in range(d_order + 1)]
    csu = [upu_s[j] for j in range(d_order + 1)]

    def ev(coeffs, m_bound, order, arg_d, q_arg):
        acc = arb(0)
        for j in range(d_order, order - 1, -1):
            ff = 1
            for m_i in range(order):
                ff *= (j - m_i)
            acc = acc * arg_d + coeffs[j] * arb(ff)
        ff_d = 1
        for m_i in range(order):
            ff_d *= (d_order + 1 - m_i)
        tail = (
            (m_bound / (r0 ** order))
            * arb(ff_d)
            * (q_arg ** (d_order + 1 - order))
            / ((arb(1) - q_arg) ** (order + 1))
        )
        return acc + arb(0, tail.upper())

    p0 = ev(cs, m_p, 0, d_ball, q_val)
    if not (p0 > 0):
        return None
    p1 = ev(cs, m_p, 1, d_ball, q_val)
    p2 = ev(cs, m_p, 2, d_ball, q_val)
    p3 = ev(cs, m_p, 3, d_ball, q_val)

    d2_box = (p0 * p2 - p1 * p1) / (p0 * p0)
    d3_box = (p0 * p0 * p3 - arb(3) * p0 * p1 * p2 + arb(2) * p1 * p1 * p1) / (p0 * p0 * p0)
    if target_idx == 1:
        return d3_box
    if d2_box > 0:
        return d2_box

    q0 = ev(csu, m_u, 0, d_ball, q_val)
    q1 = ev(csu, m_u, 1, d_ball, q_val)
    q2 = ev(csu, m_u, 2, d_ball, q_val)
    ud2u_box = (q2 * p0 * p0 - arb(2) * q1 * p1 * p0 - q0 * p2 * p0 + arb(2) * q0 * p1 * p1) / (p0 * p0 * p0)

    u_m = (a * b).sqrt().mid()
    p_pt_s, _ = P_and_uPu_at_point_nu(nu_pt, u_m, d_order=d_order, k_terms=k_terms)
    m_pt, _ = _M_and_Mu_circle(nu_pt, r0, u_m)
    d_pt = (v_m - nu_pt).mid()
    r_pt = abs(d_pt).upper()
    q_pt = r_pt / r0
    cs_pt = [p_pt_s[j] for j in range(d_order + 1)]
    pt0 = ev(cs_pt, m_pt, 0, d_pt, q_pt)
    if not (pt0 > 0):
        return None
    pt1 = ev(cs_pt, m_pt, 1, d_pt, q_pt)
    pt2 = ev(cs_pt, m_pt, 2, d_pt, q_pt)
    d2_pt = (pt0 * pt2 - pt1 * pt1) / (pt0 * pt0)

    nu_eval = nu_pt + d_pt
    r_lu = abs(b.log() - u_m.log()).max(abs(u_m.log() - a.log()))
    r_nu = abs(d - nu_eval).max(abs(nu_eval - c))
    err = abs(d3_box) * r_nu + abs(ud2u_box) * r_lu
    return d2_pt + arb(0, err.upper())


def _cert_2d_region(u0, u1, v0, v1, j01_lo, target_idx=0, max_boxes=25000):
    stack = [(u0, u1, v0, v1)]
    boxes = 0
    pruned = 0
    while stack:
        a, b, c, d = stack.pop()
        if target_idx == 0 and (c > 0) and (arb(2) * c * (j01_lo / (arb(2) * b)).asinh() >= arb(6)):
            pruned += 1
            continue
        boxes += 1
        assert boxes <= max_boxes, f"2D cert exceeded max_boxes at [{a},{b}]x[{c},{d}]"
        val = _eval_centered_box(a, b, c, d, target_idx=target_idx, d_order=14, k_terms=12)
        if val is not None and val > 0:
            continue
        r_lu = (b / a).log()
        w_v = d - c
        if r_lu >= arb(2) * w_v:
            m_u = (a * b).sqrt()
            stack.append((m_u, b, c, d))
            stack.append((a, m_u, c, d))
        else:
            m_v = (c + d) / arb(2)
            stack.append((a, b, m_v, d))
            stack.append((a, b, c, m_v))
    return boxes, pruned


def verify_2d_compact_domain(u_star, j01, u0=arb(1) / arb(500)):
    """
    Certify d^2/dnu^2 log P_nu(u) > 0 on ([1/500, u_*] x [0, 8/5]) \\ {(u_*, 0)},
    and verify that the upper boundary nu = 8/5 lies strictly inside the Stage 2
    No-IBP cone for all u in (0, u_*].
    """
    nu_max = arb(8) / arb(5)
    j01_lo = j01.lower()
    k_top = arb(2) * nu_max * (j01_lo / (arb(2) * u_star.upper())).asinh()
    assert k_top > arb(6)

    eps = arb(1) / arb(100)
    u_lo = u_star.lower()
    u_hi = u_star.upper()

    old_dps = flint.ctx.dps
    flint.ctx.dps = 40
    try:
        b_c, p_c = _cert_2d_region(u_lo - eps, u_hi, arb(0), eps, j01_lo, target_idx=1)
        b_1, p_1 = _cert_2d_region(u0, u_lo - eps, arb(0), eps, j01_lo, target_idx=0)
        b_2, p_2 = _cert_2d_region(u0, u_hi, eps, nu_max, j01_lo, target_idx=0)
    finally:
        flint.ctx.dps = old_dps

    return {
        "k_top": k_top,
        "corner_d3": (b_c, p_c),
        "strip_bot": (b_1, p_1),
        "main_region": (b_2, p_2),
    }


def run_all():
    t_start = time.time()
    print("=== Stage 0: Fundamental Bessel Constants ===")
    j01, j1_j01, c1, m0 = enclose_bessel_constants()
    print(f"  j_{{0,1}} = {j01.str(38)}")
    print(f"  J_1(j01)= {j1_j01.str(38)}")
    print(f"  C_1     = {c1.str(38)}")
    print(f"  M_0     = {m0.str(38)}")

    print("\n=== Stage 1: Exact Refutations (Theorem 1 & Theorem 2) ===")
    ref = verify_refutations()
    print(f"  nu=1/2, u=1 diff = {ref['diff_half_u1'].str(20)} < 0 [PASS]")
    print(f"  u_disc(1/2)      = {ref['u_disc_half'].str(38)}")
    print(f"  nu=1, u=2 diff   = {ref['diff_nu1_u2'].str(20)} < 0 [PASS]")
    print(f"  nu=2, u=5 diff   = {ref['diff_nu2_u5'].str(20)} < 0 [PASS]")

    print("\n=== Stage 2: Global No-IBP Dixon-Ferrar Cone (K >= 6) ===")
    lhs, rhs = verify_no_ibp_cone(j01, m0)
    print(f"  K=6: lhs = {lhs.str(12)} > rhs = {rhs.str(12)} [PASS]")

    print("\n=== Stage 3: Elementary Rational Proof of Phi_0(u) < 0 for ALL u >= 3 ===")
    n_v = verify_large_u_rational()
    print(f"  Numerator coeffs in v = u - 3: {[int(c) for c in n_v]} (ALL < 0) [PASS]")

    print("\n=== Stage 4: Continuous 1D QUAD-IBP on u in (0, 1/500], L in [0, 6] ===")
    t4 = time.time()
    q_boxes, q_min, q_rel = verify_small_u_quad_ibp(j01, j1_j01, c1)
    print(
        f"  boxes = {q_boxes}, min_margin = {q_min.str(8)}, "
        f"min_rel_margin = {q_rel.str(6)} ({time.time()-t4:.2f}s) [PASS]"
    )

    print("\n=== Stage 5: 1D FLINT/Arb Certification of Phi_0 & Psi_0 on [1/500, 3] ===")
    t5 = time.time()
    res_1d = verify_1d_thresholds()
    print(f"  u_*    = {res_1d['u_star'].str(38)}")
    print(f"  u_conv = {res_1d['u_conv'].str(38)}")
    print(f"  Phi_0 boxes (pos, mono, neg) = {res_1d['phi_boxes']}")
    print(f"  Psi_0 boxes (pos, mono, neg) = {res_1d['psi_boxes']} ({time.time()-t5:.2f}s) [PASS]")

    print("\n=== Stage 6: 2D FLINT/Arb Certification of [1/500, u_*] x [0, 8/5] ===")
    t6 = time.time()
    res_2d = verify_2d_compact_domain(res_1d["u_star"], j01)
    print(f"  K(u_*, 8/5) = {res_2d['k_top'].str(10)} > 6 [PASS]")
    print(f"  corner_d3   = {res_2d['corner_d3']} [PASS]")
    print(f"  strip_bot   = {res_2d['strip_bot']} [PASS]")
    print(f"  main_region = {res_2d['main_region']} ({time.time()-t6:.2f}s) [PASS]")

    print(f"\nALL_ZERO_FLOAT_CERTIFICATES_PASS (total {time.time()-t_start:.2f}s)")
    return {
        "j01": j01,
        "c1": c1,
        "m0": m0,
        "ref": ref,
        "res_1d": res_1d,
        "res_2d": res_2d,
    }


if __name__ == "__main__":
    run_all()
