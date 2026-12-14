"""
Pytest verification suite (run with `pytest -W error`) covering:
  1. AST (0, 0, 0) zero-float compliance gate on verify/verify_zero_float.py.
  2. All rigorous positive certification stages (0 through 6).
  3. Adversarial negative controls verifying each boundary and sharpness claim.
"""

import ast
from pathlib import Path
import sys
import pytest
from flint import arb

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verify"))

import verify_zero_float as vzf  # noqa: E402


# ---------------------------------------------------------------------------
# 1. AST (0, 0, 0) Zero-Float Compliance Gate
# ---------------------------------------------------------------------------

def test_ast_zero_float_gate():
    src_path = ROOT / "verify" / "verify_zero_float.py"
    tree = ast.parse(src_path.read_text(encoding="utf-8"))

    float_literals = []
    float_calls = []
    forbidden_imports = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals.append((node.lineno, node.value))
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls.append(node.lineno)
            elif isinstance(node.func, ast.Attribute) and node.func.attr == "float":
                float_calls.append(node.lineno)
        elif isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                if top in {"math", "numpy", "scipy", "mpmath"}:
                    forbidden_imports.append((node.lineno, alias.name))
        elif isinstance(node, ast.ImportFrom) and node.module:
            top = node.module.split(".")[0]
            if top in {"math", "numpy", "scipy", "mpmath"}:
                forbidden_imports.append((node.lineno, node.module))

    assert (len(float_literals), len(float_calls), len(forbidden_imports)) == (0, 0, 0), (
        f"AST zero-float violation: literals={float_literals}, "
        f"float_calls={float_calls}, imports={forbidden_imports}"
    )


# ---------------------------------------------------------------------------
# 2. Positive Certificate Tests
# ---------------------------------------------------------------------------

def test_stage0_bessel_constants():
    j01, j1_j01, c1, m0 = vzf.enclose_bessel_constants()
    assert j01.bessel_j(arb(0)).contains(arb(0))
    assert c1 > arb(82) / arb(100) and c1 < arb(83) / arb(100)
    assert m0 > arb(51) / arb(100) and m0 < arb(52) / arb(100)


def test_stage1_refutations():
    ref = vzf.verify_refutations()
    assert ref["diff_half_u1"] < 0
    assert ref["diff_nu1_u2"] < 0
    assert ref["diff_nu2_u5"] < 0
    assert ref["u_disc_half"] > arb(8966) / arb(10000)
    assert ref["u_disc_half"] < arb(8967) / arb(10000)


def test_stage2_no_ibp_cone():
    j01, _, _, m0 = vzf.enclose_bessel_constants()
    lhs, rhs = vzf.verify_no_ibp_cone(j01, m0)
    assert lhs > rhs


def test_stage3_large_u_rational():
    n_v = vzf.verify_large_u_rational()
    assert len(n_v) == 6
    assert all(c < 0 for c in n_v)


def test_stage4_small_u_quad_ibp():
    j01, j1_j01, c1, _ = vzf.enclose_bessel_constants()
    boxes, min_margin, min_rel = vzf.verify_small_u_quad_ibp(j01, j1_j01, c1)
    assert boxes > 0
    assert min_margin > 0
    assert min_rel > 0


def test_stage5_and_6_full_1d_2d():
    j01, _, _, _ = vzf.enclose_bessel_constants()
    res_1d = vzf.verify_1d_thresholds()
    assert res_1d["u_star"] > arb(340320) / arb(10**6)
    assert res_1d["u_star"] < arb(340321) / arb(10**6)
    assert res_1d["u_conv"] > arb(639106) / arb(10**6)
    assert res_1d["u_conv"] < arb(639107) / arb(10**6)

    res_2d = vzf.verify_2d_compact_domain(res_1d["u_star"], j01)
    assert res_2d["k_top"] > arb(6)
    assert res_2d["corner_d3"][0] > 0
    assert res_2d["strip_bot"][0] > 0
    assert res_2d["main_region"][0] > 0


# ---------------------------------------------------------------------------
# 3. Adversarial Negative Controls
# ---------------------------------------------------------------------------

def test_negative_control_weighted_sharpness():
    """
    Theorem 1 sharpness: for c < 1/(4*nu), the weighted inequality
    (1/2 + c)*P_{nu-1}(u) + (1/2 - c)*P_{nu+1}(u) >= P_nu(u) MUST fail for large u.
    Test nu = 1 with c = 1/4 - 1/100 = 24/100 (just below 1/4) at u = 20.
    """
    nu = arb(1)
    u = arb(20)
    c_bad = arb(24) / arb(100)
    p_m = u.bessel_i(nu - arb(1)) * u.bessel_k(nu - arb(1))
    p_0 = u.bessel_i(nu) * u.bessel_k(nu)
    p_p = u.bessel_i(nu + arb(1)) * u.bessel_k(nu + arb(1))
    val_bad = (arb(1) / arb(2) + c_bad) * p_m + (arb(1) / arb(2) - c_bad) * p_p - p_0
    assert val_bad < 0, "Expected weighted inequality to fail for c < 1/(4*nu) at large u"

    c_sharp = arb(1) / arb(4)
    val_sharp = (arb(1) / arb(2) + c_sharp) * p_m + (arb(1) / arb(2) - c_sharp) * p_p - p_0
    assert val_sharp > 0, "Expected sharp weight c = 1/(4*nu) to hold strictly"


def test_negative_control_phi0_past_threshold():
    """Theorem 3 necessity: Phi_0(u) < 0 immediately past u_* (e.g. u = 3404/10000)."""
    vals = vzf._eval_phi0_psi0(arb(3404) / arb(10000))
    assert vals is not None
    assert vals[0] < 0, "Expected Phi_0(0.3404) < 0"


def test_negative_control_psi0_past_threshold():
    """Theorem 5 necessity: Psi_0(u) < 0 immediately past u_conv (e.g. u = 6392/10000)."""
    vals = vzf._eval_phi0_psi0(arb(6392) / arb(10000))
    assert vals is not None
    assert vals[2] < 0, "Expected Psi_0(0.6392) < 0"


def test_negative_control_no_ibp_below_k0():
    """Adversarial check: No-IBP inequality lhs(K) > rhs(K) FAILS at K = 5."""
    j01, _, _, m0 = vzf.enclose_bessel_constants()
    k_bad = arb(5)
    c0 = arb(3) / arb(4)
    l_bad = k_bad / j01
    lhs = (c0 * c0) * (arb(1) - (l_bad * l_bad + arb(2)) * (-l_bad).exp() + (arb(-2) * l_bad).exp())
    rhs = (
        m0 * (-k_bad).exp() * (k_bad * k_bad + arb(4) * k_bad + arb(6))
        + (m0 * m0) * (arb(-2) * k_bad).exp() * (arb(2) * k_bad * k_bad + arb(4) * k_bad + arb(3))
    )
    assert lhs < rhs, "Expected No-IBP margin to fail at K = 5"


def test_negative_control_discrete_reverse_turan():
    """Theorem 5: P_{nu-1}(u)*P_{nu+1}(u) - P_nu(u)^2 < 0 for large u."""
    for nu_int, u_int in [(0, 1), (1, 5), (2, 10)]:
        u = arb(u_int)
        nu = arb(nu_int)
        p_m = u.bessel_i(nu - arb(1)) * u.bessel_k(nu - arb(1))
        p_0 = u.bessel_i(nu) * u.bessel_k(nu)
        p_p = u.bessel_i(nu + arb(1)) * u.bessel_k(nu + arb(1))
        assert p_m * p_p - p_0 * p_0 < 0


def test_negative_control_quad_ibp_rejects_large_u0():
    """Adversarial check: QUAD-IBP must fail if u_0 is pushed up to 1/200 (too large)."""
    j01, j1_j01, c1, _ = vzf.enclose_bessel_constants()
    with pytest.raises(AssertionError):
        vzf.verify_small_u_quad_ibp(j01, j1_j01, c1, u0=arb(1) / arb(200))
