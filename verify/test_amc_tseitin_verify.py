"""
Standalone deterministic pytest verification suite for `amc_tseitin_verify.py`
(pure Python standard library only; zero external dependencies).
"""
from __future__ import annotations

import ast
from fractions import Fraction
from pathlib import Path
import sys

import pytest

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

import amc_tseitin_verify as av  # noqa: E402

STRICT_ALLOWED_STDLIB = frozenset({
    "__future__",
    "fractions",
    "itertools",
    "math",
    "random",
    "typing",
})
BANNED_CALLS = frozenset({"eval", "exec", "compile", "__import__", "open"})


@pytest.fixture(scope="module")
def full_oracle_summary() -> dict:
    return av.run_all_amc_verifications(seed=av.DEFAULT_SEED)


def test_ast_purity_and_line_budget() -> None:
    target = Path(__file__).resolve().parent / "amc_tseitin_verify.py"
    source = target.read_text(encoding="utf-8")
    lines = source.splitlines()
    assert len(lines) < 2500, f"amc_tseitin_verify.py has {len(lines)} >= 2500 lines"

    tree = ast.parse(source, filename=str(target))
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name in STRICT_ALLOWED_STDLIB, f"Forbidden import {alias.name}"
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            assert mod in STRICT_ALLOWED_STDLIB, f"Forbidden from-import {mod}"
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            assert node.func.id not in BANNED_CALLS, f"Forbidden call {node.func.id}"


def test_corollary_a11_five_graphs_and_k4_slack_edge_case() -> None:
    res = av.verify_corollary_a11_graphs()
    assert res["passed"] is True
    assert res["max_abs_error"] == "0"

    expected = {
        "K4": (4, 3, 3, "2", 3, 3, 4),
        "K5": (5, 4, 3, "3", 4, 7, 8),
        "K3,3": (6, 3, 4, "5/3", 3, 4, 5),
        "Petersen": (10, 3, 5, "1", 3, 4, 5),
        "Heawood": (14, 3, 6, "1", 3, 6, 7),
    }
    for name, (n, dg, g, h_str, k, d, cap_d) in expected.items():
        row = res["graphs"][name]
        assert row["passed"] is True
        assert (row["n"], row["d_G"], row["g"], row["h"], row["k"], row["d"], row["D"]) == (
            n, dg, g, h_str, k, d, cap_d
        )
        assert all(row["checks"].values())

    edge_case = res["k4_slack_edge_case"]
    assert edge_case["k4_exact_h"] == "2"
    assert edge_case["k4_exact_hn"] == "8"
    assert edge_case["slack_hg_gt_4"] is True
    assert edge_case["slack_hn_lt_two_dG"] is True


def test_moore_inequality() -> None:
    res = av.verify_moore_inequality()
    assert res["passed"] is True
    assert res["max_abs_error"] == "0"
    assert res["base_t3"] == 6
    assert res["step_identity_ok"] is True
    assert res["checked_pairs"] == 10 * 24


def test_theorem_a1_fourier_and_rho_all_five_graphs(full_oracle_summary: dict) -> None:
    t1 = full_oracle_summary["theorem_a1_and_cor_a11"]
    assert t1["passed"] is True
    assert t1["max_abs_error"] == "0"

    graphs = t1["graphs_a1"]
    assert set(graphs.keys()) == {"K4", "K5", "K3,3", "Petersen", "Heawood"}
    k4 = graphs["K4"]
    assert k4["le_d_F_checked"] == 42
    assert k4["le_d_sigma_checked"] == 42 * 64
    assert k4["ge_D_F_checked"] == 22
    assert k4["ge_D_sigma_checked"] == 22 * 64
    assert k4["fourier_rho_direct_checks"] == 4096

    pet = graphs["Petersen"]
    assert pet["le_d_F_checked"] + pet["ge_D_F_checked"] == 32768

    hea = graphs["Heawood"]
    assert hea["le_d_F_checked"] == 82160

    for g_res in graphs.values():
        assert g_res["passed"] is True
        assert g_res["max_abs_error"] == "0"


def test_theorem_a1_concrete_numerical_witnesses() -> None:
    res = av.verify_theorem_a1_concrete_witnesses()
    assert res["passed"] is True
    assert res["max_abs_error"] == "0"
    q6 = res["Q6_eps1"]
    assert q6["D_terms_length"] == 2048
    assert q6["a1_lower_bound_ceil"] > 2048
    assert q6["beats_D_terms_length_exact"] is True
    assert q6["beats_at_eps_1_16_exact"] is True
    ram = res["Ramanujan_3reg_n6000"]
    assert ram["D_terms_length"] == 24000
    assert ram["a1_beats_D_terms_at_eps1"] is True
    assert ram["a1_beats_D_terms_at_eps_2_neg470"] is True


def test_lemma_a21_exact_s2_to_s8(full_oracle_summary: dict) -> None:
    res = full_oracle_summary["lemma_a21_s2_to_8"]
    assert res["passed"] is True
    assert res["max_abs_error"] == "0"
    for s in range(2, 9):
        row = res["per_s"][s]
        assert row["passed"] is True
        assert row["sum_abs_a"] == "1"
        assert row["moment_identity_exact_zero"] is True
        assert row["t_abs_le_1_exact"] is True
        assert row["symbolic_telescope_exact_zero"] is True
        assert row["telescope_all_vertices_zero"] is True
        assert row["decomp_all_vertices_zero"] is True
        assert row["vertices_checked"] == (1 << s)
        assert row["raw_terms"] <= s * s
        assert row["nonzero_terms"] <= s * s


def test_theorem_a22_explicit_k4_decomposition() -> None:
    res = av.verify_theorem_a22_k4()
    assert res["passed"] is True
    assert res["max_abs_error"] == "0"
    assert res["w"] == 4
    assert res["m"] == 6
    assert res["vertices_per_case"] == 64
    assert len(res["cases"]) == 4
    for c in res["cases"]:
        assert c["term_count"] <= 256
        assert c["multilinear_exact_zero"] is True


def test_theorem_b1_and_chen_moitra_upgrade_and_crossover() -> None:
    res = av.verify_theorem_b1_and_chen_moitra()
    assert res["passed"] is True
    assert res["max_abs_error"] == "0"
    assert res["exact_distribution_checks_s2_3_4"] is True
    assert len(res["chen_moitra_k4_to_25"]) == 22
    for row in res["chen_moitra_k4_to_25"]:
        assert row["s_squared_le_k"] is True
        assert Fraction(row["d_TV_lb"]) == Fraction(row["theta_lb"]) / 2
        assert Fraction(row["theta_quarter_lb"]) == Fraction(1, 1 << (2 * row["s"] - 1))
        assert row["exceeds_cm_at_k"] is True

    non_primes = {s + 1 for _, s, _ in res["non_prime_s_plus_1_witnesses"]}
    assert 4 in non_primes and 6 in non_primes

    diag = res["crossover_diagnosis"]
    assert diag["exact_all_k_ge_threshold"] == 4
    assert diag["algebraic_sufficient_threshold"] == 4
    assert diag["algebraic_all_k_ge_4_verified"] is True
    assert diag["pre_asymptotic_k_below_cm_count"] == 0
    assert diag["pre_asymptotic_k_below_cm_in_4_to_25"] == []


def test_theorem_b2_rmin_witnesses_s5_search_and_lpoly(full_oracle_summary: dict) -> None:
    b2 = full_oracle_summary["theorem_b2_and_lpoly"]
    assert b2["passed"] is True
    assert b2["max_abs_error"] == "0"

    for key, exp_s, exp_r in (
        ("r_min_2", 2, 2),
        ("r_min_3_extremal", 3, 4),
        ("r_min_3_interior", 3, 4),
        ("r_min_4", 4, 6),
    ):
        w = b2[key]
        assert w["passed"] is True
        assert w["max_abs_error"] == "0"
        assert w["s"] == exp_s and w["r"] == exp_r
        assert w["orthogonality_exact_zero"] is True
        assert w["subspace_splitting_dims"]["total"] >= 2 * exp_s - 2

    assert b2["r_min_4"]["theta"] == "1/343"

    s5 = b2["s5_r11_search"]
    assert s5["found"] is True
    assert s5["passed"] is True
    assert s5["max_abs_error"] == "0"
    assert s5["cleanest_witness"]["theta"] == "1/256"
    assert s5["cleanest_witness"]["verification"]["r"] == 11
    assert s5["cleanest_witness"]["verification"]["vertices_checked"] == 32
    assert s5["cleanest_witness"]["verification"]["subsets_checked"] == 32
    assert s5["max_theta_witness"]["verification"]["r"] == 11

    lpoly = b2["l_poly_checks"]
    for lk in ("s3_r4_extremal", "s3_r4_interior", "s4_r6", "s5_r11_cleanest", "s5_r11_max_theta"):
        assert lpoly[lk]["passed"] is True
        assert lpoly[lk]["max_abs_error"] == "0"
        assert len(lpoly[lk]["monomials"]) == lpoly[lk]["s"] + 1


def test_run_all_amc_verifications_top_level_and_determinism(full_oracle_summary: dict) -> None:
    assert full_oracle_summary["all_passed"] is True
    assert full_oracle_summary["max_abs_error"] == "0"

    b2_repeat = av.verify_theorem_b2_witnesses_and_lpoly()
    assert b2_repeat["s5_r11_search"]["cleanest_witness"]["theta"] == (
        full_oracle_summary["theorem_b2_and_lpoly"]["s5_r11_search"]["cleanest_witness"]["theta"]
    )
