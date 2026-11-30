"""Zero-dependency CLI runner for `amc_tseitin_verify.py`."""
from __future__ import annotations

import json
from pathlib import Path
import sys

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

import amc_tseitin_verify as av  # noqa: E402


def main() -> int:
    res = av.run_all_amc_verifications()
    summary = {
        "all_passed": res["all_passed"],
        "max_abs_error": res["max_abs_error"],
        "theorem_a1_and_cor_a11_passed": res["theorem_a1_and_cor_a11"]["passed"],
        "lemma_a21_s2_to_8_passed": res["lemma_a21_s2_to_8"]["passed"],
        "theorem_a22_k4_passed": res["theorem_a22_k4"]["passed"],
        "theorem_b1_and_chen_moitra_passed": res["theorem_b1_and_chen_moitra"]["passed"],
        "theorem_b2_and_lpoly_passed": res["theorem_b2_and_lpoly"]["passed"],
        "s5_r11_cleanest_theta": res["theorem_b2_and_lpoly"]["s5_r11_search"]["cleanest_witness"]["theta"],
    }
    print(json.dumps(summary, indent=2))
    return 0 if res["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
