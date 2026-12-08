"""Pytest suite for ARR-2026-2YDE42KFDY8Y3AA0 (v2) exact zero-float verification."""
from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT / "src") not in sys.path:
    sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit
import exact_verify


def test_ast_zero_float_clean() -> None:
    assert ast_zero_float_audit.main() == 0


def test_suite1_L2_symbolic_and_witnesses() -> None:
    res = exact_verify.verify_suite1_L2_symbolic_and_witnesses()
    assert res["W1"]["spectral_gap_ratio"] == "7/9"
    assert res["W2"]["spectral_gap_ratio"] == "8/9"


def test_suite2_L3_symbolic_and_witness() -> None:
    res = exact_verify.verify_suite2_L3_symbolic_and_witness()
    assert res["W3"]["lambda1"] == "225/8"
    assert res["W3"]["pi_O3"] == "4/5"


def test_suite3_L4_orbit_compression_and_enclosures() -> None:
    res = exact_verify.verify_suite3_L4_orbit_compression_and_enclosures()
    assert res["W4"]["orbit_sizes"] == [2, 8, 4, 2]
    assert res["W4"]["hopf_bound"] == "255/257"


def test_suite4_hellmann_feynman_and_susceptibility() -> None:
    res = exact_verify.verify_suite4_hellmann_feynman_and_susceptibility()
    assert res["W3_chi_gamma"] == "128/25"
    assert res["W3_susceptibility_ratio"] == "1/3"


def test_suite5_doob_projection_and_self_adjoint() -> None:
    res = exact_verify.verify_suite5_doob_projection_and_self_adjoint()
    assert res["doob_detailed_balance_8x8"] == "PASS"


def test_suite6_cross_ratio_and_hopf() -> None:
    res = exact_verify.verify_suite6_cross_ratio_and_hopf()
    assert res["L3_max_cross_ratio"] == "4096"


def test_suite7_walsh_hadamard_positivity() -> None:
    res = exact_verify.verify_suite7_walsh_hadamard_positivity()
    assert res["walsh_eigenmodes_verified"] == 30
