# Exact $2^{-\Theta(n)}$ Tseitin Phase Transition and Weak-Parity Nonnegative Rank in Algebraic Monotone Calculus

[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue.svg)](lean-toolchain)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![VeriCrate](https://vericrate.pages.dev/badge/amc-tseitin-threshold.svg)](https://vericrate.pages.dev/registry/amc-tseitin-threshold)

This repository contains the complete **Lean 4.36.0 + Mathlib4 formalization**, **pure-stdlib exact zero-error Python verifier**, and **standalone LaTeX manuscript** resolving **Section 5, Open Problem #3** of Fedor Part's [*Nonnegative Rank Bounds for the Algebraic Monotone Calculus*](https://arxiv.org/abs/2611.01055) (`arXiv:2611.01055v1` / `ECCC TR26-305`): determining the exact $\Sigma\Pi\Sigma\text{-}\mathsf{AMC}^\epsilon$ Tseitin phase-transition scale $\epsilon = 2^{-\Theta(n)}$, upgrading the weak-parity bias threshold $|\theta| = 2^{-\Theta(s)}$ and Chen--Moitra (STOC 2019, `Theorem 4.1`) unconditionally for all $k \ge 4$, and establishing structural rank bounds $r_{\min}(s) \ge 2s - 2$, $r_{\min}(4) = 6$, and the $\Omega(s^2)$ Hermite barrier for symmetric $1$-spike-orbit mixtures.

---

## 1. Main Mathematical Results

Let $`\mathrm{rk}_+^\otimes(f)`$ denote the nonnegative product rank of a polynomial $`f : \{-1,1\}^n \to \mathbb{R}`$, i.e., the minimum $r$ such that $`f(z) = \sum_{j=1}^r \eta'_j \prod_{i=1}^n (1 + \beta_{j,i} z_i)`$ with $`\eta'_j \ge 0`$ and $`\beta_{j,i} \in [-1,1]`$, which equals $\Sigma\Pi\Sigma\text{-}\mathsf{AMC}^\epsilon$ proof size up to `Cor 2.9` of `arXiv:2611.01055v1`.

| Result (`paper/Main.tex`) | Mathematical Statement | Lean 4 Identifier (`AMCTseitinThreshold`) |
| :--- | :--- | :--- |
| **Theorem A1** (Unlifted Tseitin LB) | On any connected $k$-edge-connected ($k \ge 3$) graph $G$ ($n \ge 2$, $\deg \le d$, $2d < hn$, $D = d+1$) with odd charge, $\forall \epsilon \in (0, 1]$, $\mathrm{rk}_+^\otimes(T^\epsilon) \ge \frac{\epsilon}{n-\epsilon} 2^{(1 - 2/k)D}$ (no selector lift). | `theorem_A1_tseitin_lb` |
| **Corollary A1.1** (Subsumes Part Thm 3.24) | For $d_G$-regular ($d_G \ge 3$) expanders with girth $g > 4/h$, proves $k = \min(d_G, \lceil hg \rceil) \ge 3$ and $2 d_G < hn$ via Moore's bound, yielding $\mathrm{rk}_+^\otimes(T^\epsilon) \ge \frac{\epsilon}{n-\epsilon} 2^{hn/6}$. | `corollary_A1_1_subsumes_part_thm324` |
| **Lemma A2.1** (Chebyshev Weak-Parity UB) | Chebyshev quadrature + multiplicative telescoping gives $`\delta_s^{\text{Cheb}} \ge 2^{3-2s}`$ ($s \ge 2$) such that $`\forall \lvert\theta\rvert \le \delta_s^{\text{Cheb}}`$, $`\mathrm{rk}_+^\otimes(1 + \theta \prod_{i=1}^s z_i) \le s^2`$. | `lemma_A2_1_chebyshev_weak_parity_ub` |
| **Theorem A2.2** (Cutwidth Tseitin UB) | For any connected graph ($\Delta \ge 1$) of cutwidth $w$ and $0 < \epsilon \le \min(1, 2^{3-2w})$, $`\mathrm{rk}_+^\otimes(T^\epsilon) \le 2^{\Delta-1} n \max(1, w^2) = O_\Delta(n^3)`$. | `theorem_A2_2_cutwidth_tseitin_ub` |
| **Corollary A2.3** (Phase-Transition Scale) | Pins down the Tseitin $\Sigma\Pi\Sigma\text{-}\mathsf{AMC}^\epsilon$ exponential-to-polynomial transition to $\epsilon = 2^{-\Theta(n)}$ (upgrading `Cor 3.30` from $2^{-\Theta(n \log n)}$ to $2^{-\Theta(n)}$). | `corollary_A2_3_phase_transition_scale` |
| **Theorem B1** (Weak-Parity Bias LB) | For all $s \ge 1$, $`\lvert\theta\rvert \le 1`$, $`\mathrm{rk}_+^\otimes(1 + \theta \prod_{i=1}^s z_i) \ge \frac{\lvert\theta\rvert}{1 + \lvert\theta\rvert} 2^s`$, fixing the poly-rank bias threshold at $`\lvert\theta\rvert = 2^{-\Theta(s)}`$. | `theorem_B1_weak_parity_bias_lb` |
| **Corollary B1** (Chen--Moitra Upgrade) | Drops the prime $m+1$ restriction and upgrades Chen--Moitra (`STOC 2019`, `Thm 4.1`) from $(2k)^{-\sqrt{k}}/4$ to $2^{-2\lfloor\sqrt{k}\rfloor + 1}$ unconditionally for **all** $k \ge 4$. | `corollary_B1_chen_moitra_upgrade` |
| **Theorem B2(1)** (Subspace Splitting) | 8-line weighted-orthogonality subspace-splitting lemma proves $r_{\min}(s) \ge 2s - 2$ for all $s \ge 2$ (covering both weighted `Def 4.7` and unweighted `Q 1.2`). | `theorem_B2_1_subspace_splitting_lb` |
| **Theorem B2(2)** (Exact $r_{\min}(4) = 6$) | Explicit 6-term rational witness ($\theta = 1/343$) matches `B2(1)` to establish $r_{\min}(4) = 6$. | `theorem_B2_2_rmin_4_exact` |
| **Theorem B2(3)** (Symmetric 1-Spike Barrier) | Hermite annihilator proof yields $2L \ge s - 2$, $r \ge (s^2-2s+4)/2$ (even $s$), $r \ge (s^2-s+2)/2$ (odd $s$), plus tight 11-term witness at $s=5$ ($\theta = 1/256$). | `theorem_B2_3_symmetric_1spike_hermite_barrier`, `theorem_B2_3_s5_tight_witness` |

### Honest Scope Boundaries & Open Problems
- **Constant Factor in $\epsilon = 2^{-\Theta(n)}$ ($c_1 < c_2$):** `Corollary A2.3` pins down the asymptotic transition scale at $\epsilon = 2^{-\Theta(n)}$ between the lower-bound exponent $c_1 = (1 - 2/k)h/2$ and the cutwidth upper-bound exponent $c_2 = 2w/n \le \Delta$; determining the exact sharp threshold constant $c^\star \in [c_1, c_2]$ remains open.
- **Asymmetric Weak-Parity Rank for $s \ge 5$:** While $r_{\min}(2)=2, r_{\min}(3)=4, r_{\min}(4)=6$ and every symmetric $1$-spike-orbit mixture requires $r \ge \Omega(s^2)$ (`Theorem B2(3)`), closing $2s - 2 \le r_{\min}(s) \le s^2$ for arbitrary non-symmetric mixtures at $s \ge 5$ remains open.
- **External Model Reduction Bridges:** The Lean 4 formalization proves all bounds directly over the canonical nonnegative product decomposition model `NonnegProductDecomp`; the equivalence between $\Sigma\Pi\Sigma\text{-}\mathsf{AMC}^\epsilon$ proofs (`Def 2.4`) and `NonnegProductDecomp` (`Cor 2.9` of `arXiv:2611.01055v1`), as well as the statistical-query algorithm reduction (`Prop 4.1` of `arXiv:1803.06521v2`), are cited directly from the published primary literature.
- **Deferred Problems:** Open Problems `#1`, `#5`, and `#7` of `arXiv:2611.01055v1`, as well as arbitrary-depth non-monotone arithmetic circuits, are outside the scope of this work.

---

## 2. Repository Structure

```text
amc-tseitin-threshold/
├── lean-toolchain                       # leanprover/lean4:v4.36.0
├── lakefile.toml                        # Lake project targeting AMCTseitinThreshold (pinned mathlib4 v4.36.0)
├── lake-manifest.json                   # Locked transitive commits (mathlib rev fc4f59e577...)
├── AMCTseitinThreshold.lean             # Root barrel + main_theorems_summary
├── AMCTseitinThreshold/
│   ├── AMCModel.lean                    # Finset Fourier, NonnegProductDecomp, modal_domination, canonical_refinement
│   ├── AMCTseitinLowerBound.lean        # cutFunctional, component double-counting, Theorem A1, Corollary A1.1 (Moore bound)
│   ├── AMCChebyshevUpperBound.lean      # Chebyshev moment identity, telescoping, Lemma A2.1, Theorem A2.2, Corollary A2.3
│   └── AMCWeakParityRank.lean           # Theorem B1, Corollary B1, subspace splitting (2s-2), r_min(4)=6, Hermite barrier + s=5 witness
├── scripts/
│   └── check_axioms.lean                # #print axioms audit across 26 key exported theorems
├── verify/
│   ├── amc_tseitin_verify.py            # Pure-stdlib exact rational/cyclotomic/FWHT/RREF verifier (zero external deps)
│   ├── test_amc_tseitin_verify.py       # 10-test pytest suite (AST stdlib-purity + exact checks)
│   └── run_verify.py                    # Zero-dependency CLI verification runner
├── paper/
│   └── Main.tex                         # Standalone LaTeX manuscript (arXiv-ready, complete self-contained proofs)
├── LICENSE                              # MIT License
└── CITATION.cff                         # Machine-readable citation metadata
```

Every theorem uses **only the three standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders, zero `native_decide`, and zero custom axioms.

---

## 3. Reproducing the Verification

### Lean 4.36.0 Kernel Check
Install [elan](https://github.com/leanprover/elan), fetch prebuilt Mathlib4 oleans, build the library, and verify axioms:

```bash
lake exe cache get
lake build
lake env lean scripts/check_axioms.lean
```

### Exact Symbolic Python Companion (Pure Standard Library)
Requires Python 3.10+ (plus `pytest` for the test suite):

```bash
python verify/run_verify.py
pytest verify/test_amc_tseitin_verify.py -v
```

What `verify/` checks with **exact `Fraction`, integer Walsh-Hadamard transforms, exact cyclotomic ring $\mathbb{Q}[\omega]/(\Phi_{2\ell}(\omega))$, and exact rational RREF** (`max_abs_error == "0"`):
- **Theorem A1 & Corollary A1.1:** Exact Cheeger constant $h$, edge-connectivity $k$, girth $g$, Moore bound ($g=3..30, d_G=3..12$), $\Lambda(T^\epsilon) = -\epsilon$, and $\Lambda(\rho_{F,\sigma})$ factorization/complement bounds across $K_4$ (exhaustive $4,096$ Fourier + $2,688 + 1,408$ sign checks), $K_5$, $K_{3,3}$, Petersen ($32,768$ edge subsets), Heawood ($82,160$ $|F| \le 6$ subsets + stratified sampling), $Q_6$, and 3-regular Ramanujan ($n=6,000, \epsilon = 2^{-470}$).
- **Lemma A2.1 ($s = 2..8$):** Exact cyclotomic moment identity in $\mathbb{Q}[\omega]/(\Phi_{2\ell}(\omega))$, exact multivariate polynomial telescoping over $\mathbb{Q}[t, |t|, z_1, \dots, z_\ell]$, and exhaustive $2^s$-vertex decomposition verification.
- **Theorem A2.2 ($K_4$, $w=4$):** Exact Lemma 3.27 and full multilinear polynomial equivalence in $\mathbb{Q}[z_0,\dots,z_5]$ for $\epsilon \in \{1/32, 3/59\}$ across all $64$ assignments ($\le 256$ terms).
- **Theorem B1, Corollary B1, & Theorem B2(1)–(3):** Unconditional Chen--Moitra $k \ge 4$ verification, exact rational Subspace-Splitting rank checks ($\dim \ge 2s-2$), $r_{\min}(2)=2$, $r_{\min}(3)=4$, $r_{\min}(4)=6$ ($\theta = 1/343$), exact $L_{\mathrm{poly}}$ Hermite identities, and tight $s=5, r=11$ witnesses ($\theta = 1/256$ matching Lean `s5Witness`, and $\theta = 16/225$).

---

## 4. AI-Assistance and Methodology Disclosure

In the interest of complete scholarly transparency regarding attribution: the detailed proof discovery and technical constructions (including the `cutFunctional` + Moore-bound subsumption of `Theorem 3.24`, the Chebyshev quadrature + multiplicative telescoping upgrade of `Lemma 3.28`, the 8-line subspace-splitting lemma for $r_{\min}(s) \ge 2s-2$, and the Hermite annihilator barrier with its tight $s=5, r=11$ rational witness), the Lean 4.36.0 + Mathlib4 formalization, the companion pure-stdlib exact verifier, and the drafting of the manuscript text (`paper/Main.tex`) were predominantly generated by AI systems orchestrated and directed by the author. The human author selected Section 5 Open Problem #3 of `arXiv:2611.01055v1`, steered the overall bilateral threshold proof strategy, audited the formalization of `NonnegProductDecomp`, `tseitinShift`, and every exported theorem statement against the literature, and enforced scope boundaries (such as explicitly preserving open $c_1 < c_2$ and asymmetric $s \ge 5$ gaps and citing `Cor 2.9` / `Prop 4.1` bridges) and consistency checks across both proof systems. **All mathematical claims and theorems presented in `paper/Main.tex` are independently and deterministically verified** by the Lean 4.36.0 kernel (typechecking against `mathlib4 v4.36.0` using only `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`s) and the standalone pure-stdlib exact Python verifier.

---

## 5. Citation

- **Repository:** `https://github.com/kpcpark/amc-tseitin-threshold`
- **Archival DOI:** `https://doi.org/10.5281/zenodo.24668142` (Concept DOI: `https://doi.org/10.5281/zenodo.24668141`)
- **Primary Open-Problem Source:** Fedor Part, *Nonnegative Rank Bounds for the Algebraic Monotone Calculus*, `arXiv:2611.01055v1` / `ECCC TR26-305` (2026).
