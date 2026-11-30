import AMCTseitinThreshold.AMCModel
import AMCTseitinThreshold.AMCTseitinLowerBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Field.GeomSum

/-!
# AMCTseitinThreshold.AMCChebyshevUpperBound: Chebyshev-Telescoping Weak-Parity & Cutwidth Tseitin Upper Bound

## Mathematical Context
- **`arXiv:2611.01055v1` / `ECCC TR26-305` (Fedor Part, *Nonnegative Rank Bounds for the Algebraic Monotone Calculus*):**
  - `§3.4 Lemma 3.27` (cut-telescoping identity `∑ i, B_{v_i} H_{i-1} = 1`),
  - `§3.4 Lemma 3.28` / `Theorem 3.29` / `Corollary 3.30` ($\Sigma\Pi\Sigma\text{-}\mathsf{AMC}$ vs $\Sigma\Pi\Sigma\text{-}\mathsf{AMC}_b$ separation),
  - `§5 OP #3` (exact $2^{-\Theta(n)}$ Tseitin phase-transition scale & weak-parity rank).

## Module Scope (`AMCTseitinThreshold`)
1. **Chebyshev Moment Identity (`chebyshev_moment_identity`):**
   Inverse-free pure `ℕ`-power `ω = exp(I * π / ℓ)` proof of the Chebyshev quadrature moment
   identity, plus `|chebNode ℓ j| ≤ 1` and `∑ j, |chebCoeff ℓ j| = 1`.
2. **Multiplicative Telescoping Complement & Lemma A2.1:**
   `telescoping_complement`, `chebNorm`, `deltaCheb`, `lemma_A2_1_chebyshev_weak_parity_ub`,
   and `lemma_A2_1_of_pow2` (`|θ| ≤ 2^(3 - 2s)` ⇒ `≤ s^2` nonnegative product terms).
3. **Cutwidth Tseitin Upper Bound & Phase-Transition Scale:**
   `lemma_3_27_tseitin_telescoping`, `theorem_A2_2_cutwidth_tseitin_ub` (`≤ 2^(Δ-1) * n * max 1 (w^2)`
   for `ε ≤ min 1 (2^(3 - 2w))`), and `corollary_A2_3_phase_transition_scale` (`ε = 2^(-Θ(n))`).
-/

namespace AMCTseitinThreshold

open Finset

/-! ## Section 1: Chebyshev Nodes, Quadrature Weights & Moment Identity -/

section ChebyshevMoments

/-- Chebyshev extremum nodes `t_j = cos(j π / ℓ)` for `j : Fin (ℓ + 1)`. -/
noncomputable def chebNode (ℓ : ℕ) (j : Fin (ℓ + 1)) : ℝ :=
  Real.cos ((j.val : ℝ) * Real.pi / (ℓ : ℝ))

/-- Trapezoidal endpoint weights `c_0 = c_ℓ = 1/2`, `c_j = 1` for `0 < j < ℓ`. -/
noncomputable def chebWeight (ℓ : ℕ) (j : Fin (ℓ + 1)) : ℝ :=
  if j.val = 0 ∨ j.val = ℓ then (1 / 2 : ℝ) else 1

/-- Normalized Chebyshev quadrature coefficients `a_j = (-1)^j c_j / ℓ`. -/
noncomputable def chebCoeff (ℓ : ℕ) (j : Fin (ℓ + 1)) : ℝ :=
  (-1 : ℝ) ^ j.val * chebWeight ℓ j / (ℓ : ℝ)

theorem abs_chebNode_le_one :
    ∀ (ℓ : ℕ) (j : Fin (ℓ + 1)), |chebNode ℓ j| ≤ 1 := by
  intro ℓ j
  exact Real.abs_cos_le_one _

private lemma chebWeight_pos (ℓ : ℕ) (j : Fin (ℓ + 1)) : 0 < chebWeight ℓ j := by
  unfold chebWeight
  split_ifs <;> norm_num

theorem sum_abs_chebCoeff :
    ∀ (ℓ : ℕ), 1 ≤ ℓ → ∑ j : Fin (ℓ + 1), |chebCoeff ℓ j| = 1 := by
  intro ℓ hℓ
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hterm : ∀ j : Fin (ℓ + 1), |chebCoeff ℓ j| = chebWeight ℓ j / (ℓ : ℝ) := by
    intro j
    unfold chebCoeff
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (chebWeight_pos ℓ j), abs_of_pos hℓ_pos]
  simp_rw [hterm, ← Finset.sum_div]
  have hwt_sum : ∑ j : Fin (ℓ + 1), chebWeight ℓ j = (ℓ : ℝ) := by
    unfold chebWeight
    rw [Fin.sum_univ_eq_sum_range (fun k => if k = 0 ∨ k = ℓ then (1 / 2 : ℝ) else 1) (ℓ + 1)]
    rw [Finset.sum_range_succ, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hℓ]
    have h0 : (if (0 : ℕ) = 0 ∨ (0 : ℕ) = ℓ then (1 / 2 : ℝ) else 1) = 1 / 2 := by simp
    have hℓ_eq : (if ℓ = 0 ∨ ℓ = ℓ then (1 / 2 : ℝ) else 1) = 1 / 2 := by simp
    have hmid :
        ∑ k ∈ Finset.Ico 1 ℓ, (if k = 0 ∨ k = ℓ then (1 / 2 : ℝ) else 1) =
          ∑ _k ∈ Finset.Ico 1 ℓ, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      have hk0 : k ≠ 0 := by omega
      have hkℓ : k ≠ ℓ := by omega
      simp [hk0, hkℓ]
    rw [h0, hℓ_eq, hmid, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
      Nat.cast_sub hℓ, Nat.cast_one]
    ring
  rw [hwt_sum, div_self hℓ_pos.ne']

private lemma fold_cheb_cos_symm (ℓ p r : ℕ) (hℓ : 1 ≤ ℓ) (hr : r ≤ 2 * ℓ) :
    (-1 : ℝ) ^ (2 * ℓ - r) * Real.cos (((2 * ℓ - r : ℕ) : ℝ) * Real.pi / (ℓ : ℝ)) ^ p =
      (-1 : ℝ) ^ r * Real.cos ((r : ℝ) * Real.pi / (ℓ : ℝ)) ^ p := by
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
  have hneg : (-1 : ℝ) ^ (2 * ℓ - r) = (-1 : ℝ) ^ r := by
    have hmul : (-1 : ℝ) ^ (2 * ℓ - r) * (-1 : ℝ) ^ r = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hr, pow_mul]
      norm_num
    have hsq : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc
      (-1 : ℝ) ^ (2 * ℓ - r) = ((-1 : ℝ) ^ (2 * ℓ - r) * (-1 : ℝ) ^ r) * (-1 : ℝ) ^ r := by
        rw [mul_assoc, hsq, mul_one]
      _ = (-1 : ℝ) ^ r := by rw [hmul, one_mul]
  have hcos : Real.cos (((2 * ℓ - r : ℕ) : ℝ) * Real.pi / (ℓ : ℝ)) =
      Real.cos ((r : ℝ) * Real.pi / (ℓ : ℝ)) := by
    rw [Nat.cast_sub hr, Nat.cast_mul, Nat.cast_ofNat]
    have harg : (2 * (ℓ : ℝ) - (r : ℝ)) * Real.pi / (ℓ : ℝ) =
        2 * Real.pi - (r : ℝ) * Real.pi / (ℓ : ℝ) := by
      field_simp [hℓ_ne]
    rw [harg, Real.cos_two_pi_sub]
  rw [hneg, hcos]

theorem cheb_fold_sum :
    ∀ (ℓ p : ℕ), 1 ≤ ℓ →
      2 * ∑ j : Fin (ℓ + 1), (-1 : ℝ) ^ j.val * chebWeight ℓ j * chebNode ℓ j ^ p =
        ∑ r ∈ Finset.range (2 * ℓ), (-1 : ℝ) ^ r * Real.cos ((r : ℝ) * Real.pi / (ℓ : ℝ)) ^ p := by
  intro ℓ p hℓ
  let f : ℕ → ℝ := fun r => (-1 : ℝ) ^ r * Real.cos ((r : ℝ) * Real.pi / (ℓ : ℝ)) ^ p
  have hlhs :
      2 * ∑ j : Fin (ℓ + 1), (-1 : ℝ) ^ j.val * chebWeight ℓ j * chebNode ℓ j ^ p =
        f 0 + 2 * (∑ j ∈ Finset.Ico 1 ℓ, f j) + f ℓ := by
    have hcongr :
        (∑ j : Fin (ℓ + 1), (-1 : ℝ) ^ j.val * chebWeight ℓ j * chebNode ℓ j ^ p) =
          ∑ k ∈ Finset.range (ℓ + 1), (if k = 0 ∨ k = ℓ then (1 / 2 : ℝ) else 1) * f k := by
      unfold chebWeight chebNode
      rw [Fin.sum_univ_eq_sum_range (fun k =>
        (-1 : ℝ) ^ k * (if k = 0 ∨ k = ℓ then (1 / 2 : ℝ) else 1) *
          Real.cos ((k : ℝ) * Real.pi / (ℓ : ℝ)) ^ p) (ℓ + 1)]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [f]
      ring
    rw [hcongr, Finset.sum_range_succ, ← Nat.Ico_zero_eq_range,
      Finset.sum_eq_sum_Ico_succ_bot hℓ]
    have h0 : (if (0 : ℕ) = 0 ∨ (0 : ℕ) = ℓ then (1 / 2 : ℝ) else 1) = 1 / 2 := by simp
    have hℓ_eq : (if ℓ = 0 ∨ ℓ = ℓ then (1 / 2 : ℝ) else 1) = 1 / 2 := by simp
    have hmid :
        ∑ k ∈ Finset.Ico 1 ℓ, (if k = 0 ∨ k = ℓ then (1 / 2 : ℝ) else 1) * f k =
          ∑ k ∈ Finset.Ico 1 ℓ, f k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      have hk0 : k ≠ 0 := by omega
      have hkℓ : k ≠ ℓ := by omega
      simp [hk0, hkℓ]
    rw [h0, hℓ_eq, hmid]
    ring
  have hrhs :
      ∑ r ∈ Finset.range (2 * ℓ), f r = f 0 + 2 * (∑ j ∈ Finset.Ico 1 ℓ, f j) + f ℓ := by
    have hsplit : Finset.range (2 * ℓ) = Finset.Ico 0 ℓ ∪ Finset.Ico ℓ (2 * ℓ) := by
      ext r
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.Ico 0 ℓ) (Finset.Ico ℓ (2 * ℓ)) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      rw [Finset.mem_Ico] at hr1 hr2
      omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_eq_sum_Ico_succ_bot hℓ,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : ℓ < 2 * ℓ)]
    have hbij : ∑ r ∈ Finset.Ico (ℓ + 1) (2 * ℓ), f r = ∑ j ∈ Finset.Ico 1 ℓ, f j := by
      refine Finset.sum_bij (fun r _ => 2 * ℓ - r) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_Ico] at hr ⊢
        omega
      · intro r₁ hr₁ r₂ hr₂ hEq
        rw [Finset.mem_Ico] at hr₁ hr₂
        omega
      · intro j hj
        rw [Finset.mem_Ico] at hj
        exact ⟨2 * ℓ - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr
        rw [Finset.mem_Ico] at hr
        exact (fold_cheb_cos_symm ℓ p r hℓ (by omega)).symm
    rw [hbij]
    ring
  rw [hlhs, hrhs]

/-- Primitive `2ℓ`-th root of unity `ω = exp(I * π / ℓ)` used in pure `ℕ`-power moment proofs. -/
noncomputable def chebOmega (ℓ : ℕ) : ℂ :=
  Complex.exp (Complex.I * Real.pi / (ℓ : ℝ))

private lemma chebOmega_pow (ℓ k : ℕ) :
    chebOmega ℓ ^ k = Complex.exp ((((k : ℝ) * Real.pi / (ℓ : ℝ) : ℝ) : ℂ) * Complex.I) := by
  unfold chebOmega
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma chebOmega_pow_re (ℓ k : ℕ) :
    (chebOmega ℓ ^ k).re = Real.cos ((k : ℝ) * Real.pi / (ℓ : ℝ)) := by
  rw [chebOmega_pow, Complex.exp_ofReal_mul_I_re]

private lemma chebOmega_pow_two_mul (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    chebOmega ℓ ^ (2 * ℓ) = 1 := by
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
  rw [chebOmega_pow]
  have harg : ((((2 * ℓ : ℕ) : ℝ) * Real.pi / (ℓ : ℝ) : ℝ) : ℂ) * Complex.I =
      2 * Real.pi * Complex.I := by
    have hreal : ((2 * ℓ : ℕ) : ℝ) * Real.pi / (ℓ : ℝ) = 2 * Real.pi := by
      push_cast
      field_simp [hℓ_ne]
    rw [hreal]
    push_cast
    ring
  rw [harg, Complex.exp_two_pi_mul_I]

private lemma chebOmega_pow_self (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    chebOmega ℓ ^ ℓ = -1 := by
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
  rw [chebOmega_pow]
  have hreal : (ℓ : ℝ) * Real.pi / (ℓ : ℝ) = Real.pi := by field_simp [hℓ_ne]
  rw [hreal, Complex.exp_pi_mul_I]

private lemma chebOmega_pow_ne_one (ℓ m : ℕ) (hℓ : 1 ≤ ℓ) (hm0 : 0 < m) (hm2 : m < 2 * ℓ) :
    chebOmega ℓ ^ m ≠ 1 := by
  intro hEq
  have hre : (chebOmega ℓ ^ m).re = 1 := by rw [hEq]; simp
  rw [chebOmega_pow_re] at hre
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hm_lt : (m : ℝ) < 2 * (ℓ : ℝ) := by exact_mod_cast hm2
  have harg_pos : 0 < (m : ℝ) * Real.pi / (ℓ : ℝ) := by
    positivity [Real.pi_pos]
  have harg_lt : (m : ℝ) * Real.pi / (ℓ : ℝ) < 2 * Real.pi := by
    rw [div_lt_iff₀ hℓ_pos]
    nlinarith [Real.pi_pos]
  have hzero := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) harg_lt).mp hre
  linarith

private lemma chebOmega_mul_two_cos (ℓ r : ℕ) :
    chebOmega ℓ ^ r * (2 * (Real.cos ((r : ℝ) * Real.pi / (ℓ : ℝ)) : ℂ)) =
      chebOmega ℓ ^ (2 * r) + 1 := by
  let θ : ℝ := (r : ℝ) * Real.pi / (ℓ : ℝ)
  have hcos : (2 * (Real.cos θ : ℂ)) =
      Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_cos, Complex.two_cos, neg_mul]
  have h2r : Complex.exp ((θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I) = chebOmega ℓ ^ (2 * r) := by
    rw [chebOmega_pow]
    congr 1
    dsimp only [θ]
    push_cast
    ring
  rw [chebOmega_pow, hcos, mul_add, ← Complex.exp_add, ← Complex.exp_add, h2r, add_neg_cancel,
    Complex.exp_zero]

theorem chebOmega_pow_two_cos_pow :
    ∀ (ℓ r p : ℕ),
      chebOmega ℓ ^ (r * p) * (2 * (Real.cos ((r : ℝ) * Real.pi / (ℓ : ℝ)) : ℂ)) ^ p =
        (chebOmega ℓ ^ (2 * r) + 1) ^ p := by
  intro ℓ r p
  rw [pow_mul, ← mul_pow, chebOmega_mul_two_cos]

theorem chebyshev_moment_identity :
    ∀ (ℓ p : ℕ), 1 ≤ ℓ → p ≤ ℓ →
      ∑ j : Fin (ℓ + 1), chebCoeff ℓ j * chebNode ℓ j ^ p =
        if p = ℓ then (1 : ℝ) / (2 : ℝ) ^ (ℓ - 1) else 0 := by
  intro ℓ p hℓ hp
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hfold := cheb_fold_sum ℓ p hℓ
  have hcomplex :
      (∑ r ∈ Finset.range (2 * ℓ),
        (-1 : ℂ) ^ r * (2 * (Real.cos ((r : ℝ) * Real.pi / (ℓ : ℝ)) : ℂ)) ^ p) =
        if p = ℓ then 4 * (ℓ : ℂ) else 0 := by
    have hrewrite : ∀ r : ℕ,
        (-1 : ℂ) ^ r * (2 * (Real.cos ((r : ℝ) * Real.pi / (ℓ : ℝ)) : ℂ)) ^ p =
          ∑ k ∈ Finset.range (p + 1),
            (p.choose k : ℂ) * (chebOmega ℓ ^ (ℓ - p + 2 * k)) ^ r := by
      intro r
      have hneg1 : (-1 : ℂ) ^ r = chebOmega ℓ ^ (r * (ℓ - p)) * chebOmega ℓ ^ (r * p) := by
        rw [← pow_add, ← mul_add, Nat.sub_add_cancel hp, mul_comm r ℓ, pow_mul,
          chebOmega_pow_self ℓ hℓ]
      rw [hneg1, mul_assoc, chebOmega_pow_two_cos_pow, add_pow]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_pow, mul_one, ← pow_mul]
      calc
        chebOmega ℓ ^ (r * (ℓ - p)) * (chebOmega ℓ ^ (2 * r * k) * (p.choose k : ℂ))
          = (p.choose k : ℂ) * (chebOmega ℓ ^ (r * (ℓ - p)) * chebOmega ℓ ^ (r * (2 * k))) := by
            have hidx : 2 * r * k = r * (2 * k) := by ring
            rw [hidx]; ring
        _ = (p.choose k : ℂ) * (chebOmega ℓ ^ (ℓ - p + 2 * k)) ^ r := by
            rw [← pow_add, ← mul_add, mul_comm r (ℓ - p + 2 * k), pow_mul]
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hgeom : ∀ k ∈ Finset.range (p + 1),
        (∑ r ∈ Finset.range (2 * ℓ), (chebOmega ℓ ^ (ℓ - p + 2 * k)) ^ r) =
          if ℓ - p + 2 * k = 0 ∨ ℓ - p + 2 * k = 2 * ℓ then (2 * ℓ : ℂ) else 0 := by
      intro k hk
      have hk_le : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      let m := ℓ - p + 2 * k
      have hm_le : m ≤ 2 * ℓ := by dsimp only [m]; omega
      split_ifs with h0
      · rcases h0 with h0 | h2ℓ
        · have hw : chebOmega ℓ ^ (ℓ - p + 2 * k) = 1 := by rw [h0, pow_zero]
          simp [hw]
        · have hw : chebOmega ℓ ^ (ℓ - p + 2 * k) = 1 := by
            rw [h2ℓ, chebOmega_pow_two_mul ℓ hℓ]
          simp [hw]
      · push Not at h0
        have hm0 : 0 < m := by omega
        have hm2 : m < 2 * ℓ := by omega
        have hw_ne : chebOmega ℓ ^ m ≠ 1 := chebOmega_pow_ne_one ℓ m hℓ hm0 hm2
        change (∑ r ∈ Finset.range (2 * ℓ), (chebOmega ℓ ^ m) ^ r) = 0
        rw [geom_sum_eq hw_ne, ← pow_mul, mul_comm m (2 * ℓ), pow_mul,
          chebOmega_pow_two_mul ℓ hℓ, one_pow, sub_self, zero_div]
    have hcongr :
        (∑ k ∈ Finset.range (p + 1), (p.choose k : ℂ) *
          ∑ r ∈ Finset.range (2 * ℓ), (chebOmega ℓ ^ (ℓ - p + 2 * k)) ^ r) =
          ∑ k ∈ Finset.range (p + 1), (p.choose k : ℂ) *
            (if ℓ - p + 2 * k = 0 ∨ ℓ - p + 2 * k = 2 * ℓ then (2 * ℓ : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hgeom k hk]
    rw [hcongr]
    split_ifs with hpℓ
    · subst hpℓ
      have h0_mem : 0 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
      have hp_mem : p ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
      have hne_0p : (0 : ℕ) ≠ p := by omega
      have hsimp : ∀ k ∈ Finset.range (p + 1),
          (p.choose k : ℂ) * (if p - p + 2 * k = 0 ∨ p - p + 2 * k = 2 * p then (2 * p : ℂ) else 0) =
            if k = 0 ∨ k = p then (2 * p : ℂ) else 0 := by
        intro k hk
        have hk_le : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hiff : p - p + 2 * k = 0 ∨ p - p + 2 * k = 2 * p ↔ k = 0 ∨ k = p := by omega
        simp only [hiff]
        split_ifs with hkp
        · rcases hkp with rfl | rfl <;> simp
        · simp
      rw [Finset.sum_congr rfl hsimp]
      have hsub : ({0, p} : Finset ℕ) ⊆ Finset.range (p + 1) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hne_0p]
        simp [hne_0p, hne_0p.symm]
        ring
      · intro k _ hk_not
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
        simp [hk_not.1, hk_not.2]
    · apply Finset.sum_eq_zero
      intro k hk
      have hk_le : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hno : ¬(ℓ - p + 2 * k = 0 ∨ ℓ - p + 2 * k = 2 * ℓ) := by omega
      have hite :
          (if ℓ - p + 2 * k = 0 ∨ ℓ - p + 2 * k = 2 * ℓ then (2 * ℓ : ℂ) else 0) = 0 := by
        split_ifs
        rfl
      rw [hite, mul_zero]
  have hreal_fold :
      (2 : ℝ) ^ p * ∑ r ∈ Finset.range (2 * ℓ),
        (-1 : ℝ) ^ r * Real.cos ((r : ℝ) * Real.pi / (ℓ : ℝ)) ^ p =
        if p = ℓ then 4 * (ℓ : ℝ) else 0 := by
    have hre := congrArg Complex.re hcomplex
    have hcast :
        (∑ r ∈ Finset.range (2 * ℓ),
          (-1 : ℂ) ^ r * (2 * (Real.cos ((r : ℝ) * Real.pi / (ℓ : ℝ)) : ℂ)) ^ p) =
          (((2 : ℝ) ^ p * ∑ r ∈ Finset.range (2 * ℓ),
            (-1 : ℝ) ^ r * Real.cos ((r : ℝ) * Real.pi / (ℓ : ℝ)) ^ p : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_pow]
      ring
    rw [hcast, Complex.ofReal_re] at hre
    split_ifs at hre ⊢ with hpℓ
    · simpa using hre
    · simpa using hre
  have hlhs_eq :
      2 * (ℓ : ℝ) * ∑ j : Fin (ℓ + 1), chebCoeff ℓ j * chebNode ℓ j ^ p =
        ∑ r ∈ Finset.range (2 * ℓ),
          (-1 : ℝ) ^ r * Real.cos ((r : ℝ) * Real.pi / (ℓ : ℝ)) ^ p := by
    rw [← hfold, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold chebCoeff
    field_simp [hℓ_pos.ne']
  have h2p_ne : (2 : ℝ) ^ p ≠ 0 := pow_ne_zero p two_ne_zero
  have h2ℓ_ne : 2 * (ℓ : ℝ) ≠ 0 := by positivity
  split_ifs at hreal_fold ⊢ with hpℓ
  · subst hpℓ
    have h2l : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hℓ, pow_succ']
    have hsum_r : ∑ r ∈ Finset.range (2 * p),
        (-1 : ℝ) ^ r * Real.cos ((r : ℝ) * Real.pi / (p : ℝ)) ^ p =
          (4 * (p : ℝ)) / (2 : ℝ) ^ p := by
      rw [mul_comm] at hreal_fold
      exact eq_div_of_mul_eq h2p_ne hreal_fold
    rw [hsum_r, mul_comm (2 * (p : ℝ))] at hlhs_eq
    have hres := eq_div_of_mul_eq h2ℓ_ne hlhs_eq
    rw [hres, h2l]
    have hpow_ne : (2 : ℝ) ^ (p - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    field_simp [hℓ_pos.ne', hpow_ne]
    ring
  · have hsum_r : ∑ r ∈ Finset.range (2 * ℓ),
        (-1 : ℝ) ^ r * Real.cos ((r : ℝ) * Real.pi / (ℓ : ℝ)) ^ p = 0 := by
      have hmul0 : (2 : ℝ) ^ p * ∑ r ∈ Finset.range (2 * ℓ),
          (-1 : ℝ) ^ r * Real.cos ((r : ℝ) * Real.pi / (ℓ : ℝ)) ^ p = 0 := hreal_fold
      exact (mul_eq_zero.mp hmul0).resolve_left h2p_ne
    rw [hsum_r] at hlhs_eq
    exact (mul_eq_zero.mp hlhs_eq).resolve_left h2ℓ_ne

theorem chebyshev_prod_identity :
    ∀ (ℓ : ℕ) (z : Fin ℓ → Bool), 1 ≤ ℓ →
      ∑ j : Fin (ℓ + 1), chebCoeff ℓ j * ∏ i : Fin ℓ, (1 + chebNode ℓ j * pm1 (z i)) =
        (1 / (2 : ℝ) ^ (ℓ - 1)) * chi Finset.univ z := by
  intro ℓ z hℓ
  have hprod : ∀ j : Fin (ℓ + 1),
      chebCoeff ℓ j * ∏ i : Fin ℓ, (1 + chebNode ℓ j * pm1 (z i)) =
        ∑ S : Finset (Fin ℓ), (chebCoeff ℓ j * chebNode ℓ j ^ S.card) * chi S z := by
    intro j
    rw [prod_one_add_beta, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_const]
    ring
  simp_rw [hprod]
  rw [Finset.sum_comm]
  have hinner : ∀ S : Finset (Fin ℓ),
      ∑ j : Fin (ℓ + 1), chebCoeff ℓ j * chebNode ℓ j ^ S.card * chi S z =
        if S = Finset.univ then (1 / (2 : ℝ) ^ (ℓ - 1)) * chi Finset.univ z else 0 := by
    intro S
    rw [← Finset.sum_mul]
    have hcard_le : S.card ≤ ℓ := by simpa using Finset.card_le_univ S
    rw [chebyshev_moment_identity ℓ S.card hℓ hcard_le]
    have huniv : S.card = ℓ ↔ S = Finset.univ := by
      simpa using (Finset.card_eq_iff_eq_univ S)
    simp only [huniv]
    split_ifs with hS
    · subst hS; rfl
    · simp
  rw [Finset.sum_congr rfl (fun S _ => hinner S), Finset.sum_ite_eq']
  simp

end ChebyshevMoments

/-! ## Section 2: Multiplicative Telescoping Complement & Lemma A2.1 -/

section WeakParityUpperBound

theorem abs_sub_mul_pm1_eq :
    ∀ (t : ℝ) (b : Bool),
      |t| - t * pm1 b = |t| * (1 + (-strictSign t) * pm1 b) := by
  intro t b
  have h := strictSign_abs_mul t
  linear_combination pm1 b * h

theorem telescoping_complement :
    ∀ (ℓ : ℕ) (t : ℝ) (z : Fin ℓ → Bool),
      ∏ i : Fin ℓ, (1 + t * pm1 (z i)) +
          ∑ k : Fin ℓ, (1 + |t|) ^ k.val * (|t| - t * pm1 (z k)) *
            ∏ i ∈ Finset.univ.filter (fun i : Fin ℓ => k.val < i.val), (1 + t * pm1 (z i)) =
        (1 + |t|) ^ ℓ := by
  intro ℓ t z
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    let z' : Fin ℓ → Bool := fun i => z i.succ
    let P : ℝ := ∏ i : Fin ℓ, (1 + t * pm1 (z' i))
    have hprod_succ :
        ∏ i : Fin (ℓ + 1), (1 + t * pm1 (z i)) = (1 + t * pm1 (z 0)) * P := by
      rw [Fin.prod_univ_succ]
    have hfilt0 :
        ∏ i ∈ Finset.univ.filter (fun i : Fin (ℓ + 1) => (0 : ℕ) < i.val),
          (1 + t * pm1 (z i)) = P := by
      symm
      refine Finset.prod_bij (fun j _ => j.succ) ?_ ?_ ?_ ?_
      · intro j _; simp
      · intro j₁ _ j₂ _ hEq; exact Fin.succ_inj.mp hEq
      · intro i hi
        have hi0 : 0 < i.val := (Finset.mem_filter.mp hi).2
        refine ⟨⟨i.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; simp; omega
      · intro j _; rfl
    have hfilt_succ : ∀ k' : Fin ℓ,
        ∏ i ∈ Finset.univ.filter (fun i : Fin (ℓ + 1) => k'.succ.val < i.val),
          (1 + t * pm1 (z i)) =
          ∏ j ∈ Finset.univ.filter (fun j : Fin ℓ => k'.val < j.val),
            (1 + t * pm1 (z' j)) := by
      intro k'
      symm
      refine Finset.prod_bij (fun j _ => j.succ) ?_ ?_ ?_ ?_
      · intro j hj
        have hj' : k'.val < j.val := (Finset.mem_filter.mp hj).2
        simp [hj']
      · intro j₁ _ j₂ _ hEq; exact Fin.succ_inj.mp hEq
      · intro i hi
        have hi' : k'.succ.val < i.val := (Finset.mem_filter.mp hi).2
        simp only [Fin.val_succ] at hi'
        refine ⟨⟨i.val - 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
        ext; simp; omega
      · intro j _; rfl
    have hsum_succ :
        (∑ k : Fin (ℓ + 1), (1 + |t|) ^ k.val * (|t| - t * pm1 (z k)) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin (ℓ + 1) => k.val < i.val),
            (1 + t * pm1 (z i))) =
          (|t| - t * pm1 (z 0)) * P +
            (1 + |t|) * ∑ k' : Fin ℓ, (1 + |t|) ^ k'.val * (|t| - t * pm1 (z' k')) *
              ∏ j ∈ Finset.univ.filter (fun j : Fin ℓ => k'.val < j.val),
                (1 + t * pm1 (z' j)) := by
      rw [Fin.sum_univ_succ]
      congr 1
      · simp only [Fin.val_zero, pow_zero, one_mul]
        congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [hfilt_succ k']
        simp only [Fin.val_succ, z', pow_succ']
        ring
    have ih' := ih z'
    dsimp only [P] at hprod_succ hsum_succ
    rw [hprod_succ, hsum_succ, pow_succ']
    linear_combination (1 + |t|) * ih'

/-- Chebyshev normalization constant `C_ℓ = ∑ j, |a_j| (1 + |t_j|)^ℓ` (`ℓ = s - 1`). -/
noncomputable def chebNorm (s : ℕ) : ℝ :=
  ∑ j : Fin (s - 1 + 1), |chebCoeff (s - 1) j| * (1 + |chebNode (s - 1) j|) ^ (s - 1)

/-- Chebyshev weak-parity bias threshold `δ_s^Cheb = 1 / (2^(s - 2) * C_{s - 1})`. -/
noncomputable def deltaCheb (s : ℕ) : ℝ :=
  (1 : ℝ) / ((2 : ℝ) ^ (s - 2) * chebNorm s)

theorem chebNorm_pos : ∀ (s : ℕ), 2 ≤ s → 0 < chebNorm s := by
  intro s hs
  unfold chebNorm
  let j₀ : Fin (s - 1 + 1) := 0
  have hterm_nonneg : ∀ j : Fin (s - 1 + 1),
      0 ≤ |chebCoeff (s - 1) j| * (1 + |chebNode (s - 1) j|) ^ (s - 1) := fun j => by positivity
  have hj0_pos : 0 < |chebCoeff (s - 1) j₀| * (1 + |chebNode (s - 1) j₀|) ^ (s - 1) := by
    have hs1 : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s - 1)
    have hc0 : chebCoeff (s - 1) j₀ = (1 / 2 : ℝ) / ((s - 1 : ℕ) : ℝ) := by
      unfold chebCoeff chebWeight j₀
      simp
    have hcoeff_pos : 0 < |chebCoeff (s - 1) j₀| := by
      rw [hc0, abs_of_pos (by positivity)]
      positivity
    have hpow_pos : 0 < (1 + |chebNode (s - 1) j₀|) ^ (s - 1) := by positivity
    exact mul_pos hcoeff_pos hpow_pos
  exact lt_of_lt_of_le hj0_pos (Finset.single_le_sum (fun j _ => hterm_nonneg j) (Finset.mem_univ j₀))

theorem chebNorm_le : ∀ (s : ℕ), 2 ≤ s → chebNorm s ≤ (2 : ℝ) ^ (s - 1) := by
  intro s hs
  unfold chebNorm
  calc
    ∑ j : Fin (s - 1 + 1), |chebCoeff (s - 1) j| * (1 + |chebNode (s - 1) j|) ^ (s - 1)
      ≤ ∑ j : Fin (s - 1 + 1), |chebCoeff (s - 1) j| * (2 : ℝ) ^ (s - 1) := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          refine pow_le_pow_left₀ (by positivity) ?_ (s - 1)
          linarith [abs_chebNode_le_one (s - 1) j]
    _ = (∑ j : Fin (s - 1 + 1), |chebCoeff (s - 1) j|) * (2 : ℝ) ^ (s - 1) := by
          rw [← Finset.sum_mul]
    _ = (2 : ℝ) ^ (s - 1) := by
          rw [sum_abs_chebCoeff (s - 1) (by omega), one_mul]

theorem deltaCheb_pos : ∀ (s : ℕ), 2 ≤ s → 0 < deltaCheb s := by
  intro s hs
  unfold deltaCheb
  have := chebNorm_pos s hs
  positivity

theorem pow2_le_deltaCheb :
    ∀ (s : ℕ), 2 ≤ s → (1 : ℝ) / (2 : ℝ) ^ (2 * s - 3) ≤ deltaCheb s := by
  intro s hs
  unfold deltaCheb
  have hnorm_pos : 0 < chebNorm s := chebNorm_pos s hs
  have hnorm_le : chebNorm s ≤ (2 : ℝ) ^ (s - 1) := chebNorm_le s hs
  have hden_pos : 0 < (2 : ℝ) ^ (s - 2) * chebNorm s := by positivity
  have hexp : (s - 2) + (s - 1) = 2 * s - 3 := by omega
  have hden_le : (2 : ℝ) ^ (s - 2) * chebNorm s ≤ (2 : ℝ) ^ (2 * s - 3) := by
    calc
      (2 : ℝ) ^ (s - 2) * chebNorm s ≤ (2 : ℝ) ^ (s - 2) * (2 : ℝ) ^ (s - 1) :=
        mul_le_mul_of_nonneg_left hnorm_le (by positivity)
      _ = (2 : ℝ) ^ ((s - 2) + (s - 1)) := by rw [← pow_add]
      _ = (2 : ℝ) ^ (2 * s - 3) := by rw [hexp]
  exact one_div_le_one_div_of_le hden_pos hden_le

private lemma list_sum_map_ofFn {α : Type*} :
    ∀ (n : ℕ) (f : Fin n → α) (g : α → ℝ),
      ((List.ofFn f).map g).sum = ∑ i : Fin n, g (f i) := by
  intro n f g
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.map_cons, List.sum_cons, Fin.sum_univ_succ, ih (fun i => f i.succ)]

private lemma list_sum_ofFn :
    ∀ (n : ℕ) (f : Fin n → ℝ), (List.ofFn f).sum = ∑ i : Fin n, f i := by
  intro n f
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih (fun i => f i.succ)]

private lemma list_sum_map_flatten {α : Type*} (ls : List (List α)) (g : α → ℝ) :
    (ls.flatten.map g).sum = (ls.map (fun l => (l.map g).sum)).sum := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.flatten_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

private lemma list_length_flatten {α : Type*} (ls : List (List α)) :
    ls.flatten.length = (ls.map List.length).sum := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.flatten_cons, List.length_append, List.map_cons, List.sum_cons, ih]

private lemma list_sum_nat_ofFn :
    ∀ (n : ℕ) (f : Fin n → ℕ), (List.ofFn f).sum = ∑ i : Fin n, f i := by
  intro n f
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih (fun i => f i.succ)]

private lemma abs_strictSign_eq_one (x : ℝ) : |strictSign x| = 1 := by
  unfold strictSign
  split_ifs <;> norm_num

theorem lemma_A2_1_chebyshev_weak_parity_ub :
    ∀ (s : ℕ) (θ : ℝ),
      2 ≤ s →
      |θ| ≤ deltaCheb s →
      ∃ D : NonnegProductDecomp (Fin s),
        D.terms.length ≤ s ^ 2 ∧
        ∀ z : Fin s → Bool, D.eval z = 1 + θ * chi Finset.univ z := by
  intro s θ hs hθ
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ : ℕ, s = ℓ + 1 := ⟨s - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hℓ : 1 ≤ ℓ := by omega
  have hnorm_pos : 0 < chebNorm (ℓ + 1) := chebNorm_pos (ℓ + 1) hs
  have hdelta_pos : 0 < deltaCheb (ℓ + 1) := deltaCheb_pos (ℓ + 1) hs
  let u : ℝ := θ / deltaCheb (ℓ + 1)
  have hu_le : |u| ≤ 1 := by
    dsimp only [u]
    rw [abs_div, abs_of_pos hdelta_pos, div_le_one hdelta_pos]
    exact hθ
  let mainTerm : Fin (ℓ + 1) → NonnegProductTerm (Fin (ℓ + 1)) := fun j =>
    { eta := |chebCoeff ℓ j| / chebNorm (ℓ + 1)
      eta_nonneg := by positivity
      beta := fun i => if i.val < ℓ then chebNode ℓ j else u * strictSign (chebCoeff ℓ j)
      beta_bound := fun i => by
        split_ifs
        · exact abs_chebNode_le_one ℓ j
        · rw [abs_mul, abs_strictSign_eq_one, mul_one]
          exact hu_le }
  let remTerm : Fin (ℓ + 1) → Fin ℓ → NonnegProductTerm (Fin (ℓ + 1)) := fun j k =>
    { eta := (|chebCoeff ℓ j| / chebNorm (ℓ + 1)) * (1 + |chebNode ℓ j|) ^ k.val * |chebNode ℓ j|
      eta_nonneg := by positivity
      beta := fun i =>
        if i.val < k.val then 0
        else if i.val = k.val then -strictSign (chebNode ℓ j)
        else if i.val < ℓ then chebNode ℓ j
        else 0
      beta_bound := fun i => by
        split_ifs
        · norm_num
        · rw [abs_neg, abs_strictSign_eq_one]
        · exact abs_chebNode_le_one ℓ j
        · norm_num }
  let block : Fin (ℓ + 1) → List (NonnegProductTerm (Fin (ℓ + 1))) :=
    fun j => mainTerm j :: List.ofFn (remTerm j)
  let D : NonnegProductDecomp (Fin (ℓ + 1)) := ⟨(List.ofFn block).flatten⟩
  refine ⟨D, ?_, ?_⟩
  · have hlen : D.terms.length = (ℓ + 1) ^ 2 := by
      dsimp only [D]
      rw [list_length_flatten, List.map_ofFn, list_sum_nat_ofFn]
      have hbl : ∀ j : Fin (ℓ + 1), (block j).length = 1 + ℓ := fun j => by
        simp [block, List.length_ofFn]
        omega
      simp only [Function.comp_apply, hbl, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      ring
    rw [hlen]
  · intro z
    let z' : Fin ℓ → Bool := fun i => z i.castSucc
    have hmain_eval : ∀ j : Fin (ℓ + 1),
        (mainTerm j).eval z =
          (|chebCoeff ℓ j| / chebNorm (ℓ + 1)) *
            (∏ i : Fin ℓ, (1 + chebNode ℓ j * pm1 (z' i))) *
            (1 + u * strictSign (chebCoeff ℓ j) * pm1 (z (Fin.last ℓ))) := by
      intro j
      unfold NonnegProductTerm.eval
      dsimp only [mainTerm]
      rw [Fin.prod_univ_castSucc]
      have hlast : (1 + (if (Fin.last ℓ).val < ℓ then chebNode ℓ j else u * strictSign (chebCoeff ℓ j)) *
          pm1 (z (Fin.last ℓ))) = 1 + u * strictSign (chebCoeff ℓ j) * pm1 (z (Fin.last ℓ)) := by
        simp
      have hcast :
          (∏ i : Fin ℓ, (1 + (if i.castSucc.val < ℓ then chebNode ℓ j else u * strictSign (chebCoeff ℓ j)) *
            pm1 (z i.castSucc))) =
            ∏ i : Fin ℓ, (1 + chebNode ℓ j * pm1 (z' i)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [z']
      rw [hlast, hcast, ← mul_assoc]
    have hrem_eval : ∀ (j : Fin (ℓ + 1)) (k : Fin ℓ),
        (remTerm j k).eval z =
          (|chebCoeff ℓ j| / chebNorm (ℓ + 1)) * (1 + |chebNode ℓ j|) ^ k.val *
            (|chebNode ℓ j| - chebNode ℓ j * pm1 (z' k)) *
            ∏ i ∈ Finset.univ.filter (fun i : Fin ℓ => k.val < i.val),
              (1 + chebNode ℓ j * pm1 (z' i)) := by
      intro j k
      unfold NonnegProductTerm.eval
      dsimp only [remTerm]
      rw [Fin.prod_univ_castSucc]
      have hlast :
          (1 + (if (Fin.last ℓ).val < k.val then (0 : ℝ)
            else if (Fin.last ℓ).val = k.val then -strictSign (chebNode ℓ j)
            else if (Fin.last ℓ).val < ℓ then chebNode ℓ j
            else 0) * pm1 (z (Fin.last ℓ))) = 1 := by
        have hk : k.val < ℓ := k.isLt
        simp [show ¬(ℓ < k.val) by omega, show ℓ ≠ k.val by omega]
      rw [hlast, mul_one]
      let f : Fin ℓ → ℝ := fun i =>
        1 + (if i.castSucc.val < k.val then (0 : ℝ)
          else if i.castSucc.val = k.val then -strictSign (chebNode ℓ j)
          else if i.castSucc.val < ℓ then chebNode ℓ j
          else 0) * pm1 (z i.castSucc)
      have hsplit1 :
          ∏ i : Fin ℓ, f i =
            (∏ i ∈ Finset.univ.filter (fun i : Fin ℓ => k.val < i.val), f i) *
              ∏ i ∈ Finset.univ.filter (fun i : Fin ℓ => ¬(k.val < i.val)), f i := by
        rw [Finset.prod_filter_mul_prod_filter_not]
      have hgt :
          (∏ i ∈ Finset.univ.filter (fun i : Fin ℓ => k.val < i.val), f i) =
            ∏ i ∈ Finset.univ.filter (fun i : Fin ℓ => k.val < i.val),
              (1 + chebNode ℓ j * pm1 (z' i)) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hki : k.val < i.val := (Finset.mem_filter.mp hi).2
        have hil : i.val < ℓ := i.isLt
        dsimp only [f]
        simp only [Fin.val_castSucc, z']
        split_ifs <;> first | omega | rfl
      have hk_mem : k ∈ Finset.univ.filter (fun i : Fin ℓ => ¬(k.val < i.val)) := by
        simp
      have herase :
          (Finset.univ.filter (fun i : Fin ℓ => ¬(k.val < i.val))).erase k =
            Finset.univ.filter (fun i : Fin ℓ => i.val < k.val) := by
        ext i
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne, hle⟩
          have : i.val ≠ k.val := fun h => hne (Fin.ext h)
          omega
        · intro hlt
          exact ⟨fun h => by subst h; omega, by omega⟩
      have hlt :
          (∏ i ∈ Finset.univ.filter (fun i : Fin ℓ => i.val < k.val), f i) = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        have hik : i.val < k.val := (Finset.mem_filter.mp hi).2
        dsimp only [f]
        simp [hik]
      have hfk : f k = 1 + (-strictSign (chebNode ℓ j)) * pm1 (z' k) := by
        dsimp only [f]
        simp [z']
      have hle_prod :
          (∏ i ∈ Finset.univ.filter (fun i : Fin ℓ => ¬(k.val < i.val)), f i) =
            1 + (-strictSign (chebNode ℓ j)) * pm1 (z' k) := by
        rw [← Finset.mul_prod_erase _ f hk_mem, herase, hlt, mul_one, hfk]
      change (|chebCoeff ℓ j| / chebNorm (ℓ + 1)) * (1 + |chebNode ℓ j|) ^ k.val * |chebNode ℓ j| *
          (∏ i : Fin ℓ, f i) = _
      rw [hsplit1, hgt, hle_prod]
      have habs := abs_sub_mul_pm1_eq (chebNode ℓ j) (z' k)
      calc
        (|chebCoeff ℓ j| / chebNorm (ℓ + 1)) * (1 + |chebNode ℓ j|) ^ k.val * |chebNode ℓ j| *
            ((∏ i ∈ Finset.univ.filter (fun i : Fin ℓ => k.val < i.val),
              (1 + chebNode ℓ j * pm1 (z' i))) *
              (1 + (-strictSign (chebNode ℓ j)) * pm1 (z' k)))
          = (|chebCoeff ℓ j| / chebNorm (ℓ + 1)) * (1 + |chebNode ℓ j|) ^ k.val *
              (|chebNode ℓ j| * (1 + (-strictSign (chebNode ℓ j)) * pm1 (z' k))) *
              ∏ i ∈ Finset.univ.filter (fun i : Fin ℓ => k.val < i.val),
                (1 + chebNode ℓ j * pm1 (z' i)) := by ring
        _ = _ := by rw [← habs]
    have hD_eval :
        D.eval z =
          ∑ j : Fin (ℓ + 1), ((mainTerm j).eval z + ∑ k : Fin ℓ, (remTerm j k).eval z) := by
      unfold NonnegProductDecomp.eval
      dsimp only [D]
      rw [list_sum_map_flatten, List.map_ofFn, list_sum_ofFn]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Function.comp_apply, block, List.map_cons, List.sum_cons, list_sum_map_ofFn]
    have hblock_eval : ∀ j : Fin (ℓ + 1),
        (mainTerm j).eval z + ∑ k : Fin ℓ, (remTerm j k).eval z =
          (|chebCoeff ℓ j| * (1 + |chebNode ℓ j|) ^ ℓ) / chebNorm (ℓ + 1) +
            (u / chebNorm (ℓ + 1)) * chebCoeff ℓ j *
              (∏ i : Fin ℓ, (1 + chebNode ℓ j * pm1 (z' i))) * pm1 (z (Fin.last ℓ)) := by
      intro j
      rw [hmain_eval j]
      simp_rw [hrem_eval j]
      have htel := telescoping_complement ℓ (chebNode ℓ j) z'
      have hsgn : |chebCoeff ℓ j| * strictSign (chebCoeff ℓ j) = chebCoeff ℓ j :=
        strictSign_abs_mul (chebCoeff ℓ j)
      have hfactor :
          (|chebCoeff ℓ j| / chebNorm (ℓ + 1)) *
              (∏ i : Fin ℓ, (1 + chebNode ℓ j * pm1 (z' i))) *
              (1 + u * strictSign (chebCoeff ℓ j) * pm1 (z (Fin.last ℓ))) +
            ∑ k : Fin ℓ, (|chebCoeff ℓ j| / chebNorm (ℓ + 1)) * (1 + |chebNode ℓ j|) ^ k.val *
              (|chebNode ℓ j| - chebNode ℓ j * pm1 (z' k)) *
              ∏ i ∈ Finset.univ.filter (fun i : Fin ℓ => k.val < i.val),
                (1 + chebNode ℓ j * pm1 (z' i)) =
            (|chebCoeff ℓ j| / chebNorm (ℓ + 1)) *
              (∏ i : Fin ℓ, (1 + chebNode ℓ j * pm1 (z' i)) +
                ∑ k : Fin ℓ, (1 + |chebNode ℓ j|) ^ k.val *
                  (|chebNode ℓ j| - chebNode ℓ j * pm1 (z' k)) *
                  ∏ i ∈ Finset.univ.filter (fun i : Fin ℓ => k.val < i.val),
                    (1 + chebNode ℓ j * pm1 (z' i))) +
            (u / chebNorm (ℓ + 1)) * (|chebCoeff ℓ j| * strictSign (chebCoeff ℓ j)) *
              (∏ i : Fin ℓ, (1 + chebNode ℓ j * pm1 (z' i))) * pm1 (z (Fin.last ℓ)) := by
        simp_rw [mul_assoc (|chebCoeff ℓ j| / chebNorm (ℓ + 1))]
        rw [← Finset.mul_sum]
        ring
      rw [hfactor, htel, hsgn]
      ring
    rw [hD_eval]
    simp_rw [hblock_eval, Finset.sum_add_distrib, ← Finset.sum_div]
    have hsum_norm :
        (∑ j : Fin (ℓ + 1), |chebCoeff ℓ j| * (1 + |chebNode ℓ j|) ^ ℓ) / chebNorm (ℓ + 1) = 1 := by
      have hcn : chebNorm (ℓ + 1) =
          ∑ j : Fin (ℓ + 1), |chebCoeff ℓ j| * (1 + |chebNode ℓ j|) ^ ℓ := by
        unfold chebNorm
        simp
      rw [← hcn, div_self hnorm_pos.ne']
    have hsum_prod :
        ∑ j : Fin (ℓ + 1), (u / chebNorm (ℓ + 1)) * chebCoeff ℓ j *
            (∏ i : Fin ℓ, (1 + chebNode ℓ j * pm1 (z' i))) * pm1 (z (Fin.last ℓ)) =
          θ * chi Finset.univ z := by
      have hfac :
          ∑ j : Fin (ℓ + 1), (u / chebNorm (ℓ + 1)) * chebCoeff ℓ j *
              (∏ i : Fin ℓ, (1 + chebNode ℓ j * pm1 (z' i))) * pm1 (z (Fin.last ℓ)) =
            (u / chebNorm (ℓ + 1)) *
              (∑ j : Fin (ℓ + 1), chebCoeff ℓ j * ∏ i : Fin ℓ, (1 + chebNode ℓ j * pm1 (z' i))) *
              pm1 (z (Fin.last ℓ)) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfac, chebyshev_prod_identity ℓ z' hℓ]
      have hchi : chi (Finset.univ : Finset (Fin (ℓ + 1))) z =
          chi (Finset.univ : Finset (Fin ℓ)) z' * pm1 (z (Fin.last ℓ)) := by
        unfold chi
        rw [Fin.prod_univ_castSucc]
      have htheta :
          (u / chebNorm (ℓ + 1)) * (1 / (2 : ℝ) ^ (ℓ - 1)) = θ := by
        dsimp only [u, deltaCheb]
        have hsub1 : ℓ + 1 - 2 = ℓ - 1 := by omega
        rw [hsub1]
        have hpow_ne : (2 : ℝ) ^ (ℓ - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
        field_simp [hnorm_pos.ne', hpow_ne]
      rw [hchi]
      calc
        (u / chebNorm (ℓ + 1)) * ((1 / (2 : ℝ) ^ (ℓ - 1)) * chi Finset.univ z') *
            pm1 (z (Fin.last ℓ))
          = ((u / chebNorm (ℓ + 1)) * (1 / (2 : ℝ) ^ (ℓ - 1))) *
              (chi Finset.univ z' * pm1 (z (Fin.last ℓ))) := by ring
        _ = θ * (chi Finset.univ z' * pm1 (z (Fin.last ℓ))) := by rw [htheta]
    rw [hsum_norm, hsum_prod]

theorem lemma_A2_1_of_pow2 :
    ∀ (s : ℕ) (θ : ℝ),
      2 ≤ s →
      |θ| ≤ (1 : ℝ) / (2 : ℝ) ^ (2 * s - 3) →
      ∃ D : NonnegProductDecomp (Fin s),
        D.terms.length ≤ s ^ 2 ∧
        ∀ z : Fin s → Bool, D.eval z = 1 + θ * chi Finset.univ z := by
  intro s θ hs hθ
  exact lemma_A2_1_chebyshev_weak_parity_ub s θ hs (hθ.trans (pow2_le_deltaCheb s hs))

end WeakParityUpperBound

/-! ## Section 3: Lemma 3.27 Cut-Telescoping & Theorem A2.2 Cutwidth Tseitin Upper Bound -/

section CutwidthTseitin

/-- Prefix vertex set `{v_j : j < k}` indexed by `k : ℕ`. -/
def prefVertsNat {V : Type*} [DecidableEq V] [Fintype V]
    (v : Fin (Fintype.card V) ≃ V) (k : ℕ) : Finset V :=
  (Finset.univ.filter (fun j : Fin (Fintype.card V) => j.val < k)).image v

/-- Prefix vertex set `{v_0, ..., v_{i-1}}` along ordering `v : Fin n ≃ V`. -/
def prefVerts {V : Type*} [DecidableEq V] [Fintype V]
    (v : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V)) : Finset V :=
  prefVertsNat v i.val

/-- Cut-parity witness `H_U(z) = (-1)^{c(U)} χ_{δ(U)}(z)` for vertex subset `U`. -/
noncomputable def cutParityH {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 2)
    (U : Finset V) (z : Edge G → Bool) : ℝ :=
  paritySign (∑ u ∈ U, c u) * chi (cutEdges G U) z

private lemma prefVertsNat_zero {V : Type*} [DecidableEq V] [Fintype V]
    (v : Fin (Fintype.card V) ≃ V) : prefVertsNat v 0 = ∅ := by
  ext u
  simp [prefVertsNat]

private lemma prefVertsNat_card {V : Type*} [DecidableEq V] [Fintype V]
    (v : Fin (Fintype.card V) ≃ V) : prefVertsNat v (Fintype.card V) = Finset.univ := by
  ext u
  simp only [prefVertsNat, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    iff_true]
  exact ⟨v.symm u, (v.symm u).isLt, v.apply_symm_apply u⟩

private lemma notMem_prefVertsNat {V : Type*} [DecidableEq V] [Fintype V]
    (v : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V)) :
    v i ∉ prefVertsNat v i.val := by
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨j, hj, hEq⟩
  have hij : j = i := v.injective hEq
  have hlt : j.val < i.val := (Finset.mem_filter.mp hj).2
  subst hij
  omega

private lemma prefVertsNat_succ {V : Type*} [DecidableEq V] [Fintype V]
    (v : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V)) :
    prefVertsNat v (i.val + 1) = insert (v i) (prefVertsNat v i.val) := by
  ext u
  simp only [prefVertsNat, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
    · exact Or.inr ⟨j, hlt, rfl⟩
    · have hij : j = i := Fin.ext heq
      subst hij
      exact Or.inl rfl
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨i, Nat.lt_succ_self i.val, rfl⟩
    · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩

private lemma cutParityH_empty {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 2) (z : Edge G → Bool) :
    cutParityH G c ∅ z = 1 := by
  simp [cutParityH, cutEdges_empty]

private lemma cutParityH_univ {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 2) (z : Edge G → Bool)
    (hodd : (∑ u : V, c u) = 1) :
    cutParityH G c Finset.univ z = -1 := by
  unfold cutParityH
  have huniv : (Finset.univ : Finset V) = (∅ : Finset V)ᶜ := by ext; simp
  rw [hodd, paritySign_one, huniv, cutEdges_compl, cutEdges_empty, chi_empty, mul_one]

private lemma cutParityH_insert {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 2)
    (U : Finset V) (w : V) (z : Edge G → Bool) (hw : w ∉ U) :
    cutParityH G c (insert w U) z =
      cutParityH G c U z * (paritySign (c w) * chi (cutEdges G {w}) z) := by
  unfold cutParityH
  have hins : insert w U = symmDiff U {w} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
    by_cases hx : x = w <;> simp [hx, hw]
  rw [Finset.sum_insert hw, paritySign_add, hins, cutEdges_symmDiff, ← chi_mul]
  ring

private lemma vertexViol_mul_cutParityH {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 2)
    (U : Finset V) (w : V) (z : Edge G → Bool) (hw : w ∉ U) :
    vertexViol G c w z * cutParityH G c U z =
      (cutParityH G c U z - cutParityH G c (insert w U) z) / 2 := by
  rw [cutParityH_insert G c U w z hw]
  unfold vertexViol
  ring

private lemma sum_range_sub_rev (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (f k - f (k + 1)) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem lemma_3_27_tseitin_telescoping :
    ∀ {V : Type*} [DecidableEq V] [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 2)
      (v : Fin (Fintype.card V) ≃ V) (ε : ℝ) (z : Edge G → Bool),
      (∑ u : V, c u) = 1 →
      (∑ i : Fin (Fintype.card V),
        vertexViol G c (v i) z * cutParityH G c (prefVerts v i) z) = 1 ∧
      tseitinShift G c ε z =
        ∑ i : Fin (Fintype.card V),
          vertexViol G c (v i) z * (1 - ε * cutParityH G c (prefVerts v i) z) := by
  intro V _ _ G _ c v ε z hodd
  let g : ℕ → ℝ := fun k => cutParityH G c (prefVertsNat v k) z
  have hterm : ∀ i : Fin (Fintype.card V),
      vertexViol G c (v i) z * cutParityH G c (prefVerts v i) z =
        (g i.val - g (i.val + 1)) / 2 := by
    intro i
    change vertexViol G c (v i) z * cutParityH G c (prefVertsNat v i.val) z = _
    rw [vertexViol_mul_cutParityH G c (prefVertsNat v i.val) (v i) z (notMem_prefVertsNat v i),
      ← prefVertsNat_succ v i]
  have hsum1 :
      ∑ i : Fin (Fintype.card V),
        vertexViol G c (v i) z * cutParityH G c (prefVerts v i) z = 1 := by
    calc
      ∑ i : Fin (Fintype.card V),
          vertexViol G c (v i) z * cutParityH G c (prefVerts v i) z
        = ∑ i : Fin (Fintype.card V), (g i.val - g (i.val + 1)) / 2 :=
            Finset.sum_congr rfl fun i _ => hterm i
      _ = ∑ k ∈ Finset.range (Fintype.card V), (g k - g (k + 1)) / 2 :=
            Fin.sum_univ_eq_sum_range (fun k => (g k - g (k + 1)) / 2) (Fintype.card V)
      _ = (∑ k ∈ Finset.range (Fintype.card V), (g k - g (k + 1))) / 2 := by
            rw [← Finset.sum_div]
      _ = (g 0 - g (Fintype.card V)) / 2 := by rw [sum_range_sub_rev]
      _ = 1 := by
            have hg0 : g 0 = 1 := by
              dsimp only [g]
              rw [prefVertsNat_zero, cutParityH_empty]
            have hgn : g (Fintype.card V) = -1 := by
              dsimp only [g]
              rw [prefVertsNat_card, cutParityH_univ G c z hodd]
            rw [hg0, hgn]
            norm_num
  refine ⟨hsum1, ?_⟩
  unfold tseitinShift
  have hreindex : (∑ u : V, vertexViol G c u z) =
      ∑ i : Fin (Fintype.card V), vertexViol G c (v i) z :=
    (Equiv.sum_comp v (fun u => vertexViol G c u z)).symm
  rw [hreindex]
  calc
    (∑ i : Fin (Fintype.card V), vertexViol G c (v i) z) - ε
      = (∑ i : Fin (Fintype.card V), vertexViol G c (v i) z) -
          ε * ∑ i : Fin (Fintype.card V),
            vertexViol G c (v i) z * cutParityH G c (prefVerts v i) z := by
          rw [hsum1, mul_one]
    _ = ∑ i : Fin (Fintype.card V),
          (vertexViol G c (v i) z -
            ε * (vertexViol G c (v i) z * cutParityH G c (prefVerts v i) z)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    _ = ∑ i : Fin (Fintype.card V),
          vertexViol G c (v i) z * (1 - ε * cutParityH G c (prefVerts v i) z) := by
          refine Finset.sum_congr rfl fun i _ => by ring

/-- Finite sum of `NonnegProductDecomp`s via `NonnegProductDecomp.add`. -/
def sumDecomp {ι : Type*} [Fintype ι] :
    List (NonnegProductDecomp ι) → NonnegProductDecomp ι
  | [] => ⟨[]⟩
  | D :: Ds => D.add (sumDecomp Ds)

private lemma sumDecomp_eval {ι : Type*} [Fintype ι]
    (Ds : List (NonnegProductDecomp ι)) (z : ι → Bool) :
    (sumDecomp Ds).eval z = (Ds.map (fun D => D.eval z)).sum := by
  induction Ds with
  | nil => simp [sumDecomp, NonnegProductDecomp.eval]
  | cons D Ds ih =>
    simp only [sumDecomp, NonnegProductDecomp.add_eval, List.map_cons, List.sum_cons, ih]

private lemma sumDecomp_length {ι : Type*} [Fintype ι]
    (Ds : List (NonnegProductDecomp ι)) :
    (sumDecomp Ds).terms.length = (Ds.map (fun D => D.terms.length)).sum := by
  induction Ds with
  | nil => simp [sumDecomp]
  | cons D Ds ih =>
    simp only [sumDecomp, NonnegProductDecomp.add_length, List.map_cons, List.sum_cons, ih]

private lemma abs_paritySign_eq_one (x : ZMod 2) : |paritySign x| = 1 := by
  unfold paritySign
  split_ifs <;> norm_num

private lemma one_sub_eps_cutParityH_decomp
    {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 2)
    (U : Finset V) (w : ℕ) (ε : ℝ)
    (hU : (cutEdges G U).card ≤ w) (hε_pos : 0 < ε) (hε1 : ε ≤ 1)
    (hεw : 2 ≤ w → ε ≤ (1 : ℝ) / (2 : ℝ) ^ (2 * w - 3)) :
    ∃ D : NonnegProductDecomp (Edge G),
      D.terms.length ≤ max 1 (w ^ 2) ∧
      ∀ z : Edge G → Bool, D.eval z = 1 - ε * cutParityH G c U z := by
  let S : Finset (Edge G) := cutEdges G U
  let s : ℕ := S.card
  let sg : ℝ := paritySign (∑ u ∈ U, c u)
  by_cases hs0 : s = 0
  · have hS_emp : S = ∅ := Finset.card_eq_zero.mp hs0
    have hsg_le : |ε * sg| ≤ 1 := by
      rw [abs_mul, abs_of_pos hε_pos, abs_paritySign_eq_one, mul_one]
      exact hε1
    let t : NonnegProductTerm (Edge G) :=
      { eta := 1 - ε * sg
        eta_nonneg := by linarith [(abs_le.mp hsg_le).2]
        beta := fun _ => 0
        beta_bound := fun _ => by norm_num }
    refine ⟨⟨[t]⟩, ?_, ?_⟩
    · simp
    · intro z
      unfold NonnegProductDecomp.eval NonnegProductTerm.eval cutParityH
      dsimp only [t]
      rw [show cutEdges G U = S from rfl, hS_emp, chi_empty, mul_one]
      simp [sg]
  · by_cases hs1 : s = 1
    · obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hs1
      let t : NonnegProductTerm (Edge G) :=
        { eta := 1
          eta_nonneg := by norm_num
          beta := fun e => if e = e₀ then -ε * sg else 0
          beta_bound := fun e => by
            split_ifs
            · rw [abs_mul, abs_neg, abs_of_pos hε_pos, abs_paritySign_eq_one, mul_one]
              exact hε1
            · norm_num }
      refine ⟨⟨[t]⟩, ?_, ?_⟩
      · simp
      · intro z
        unfold NonnegProductDecomp.eval NonnegProductTerm.eval cutParityH
        dsimp only [t]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
        have hprod :
            (∏ e : Edge G, (1 + (if e = e₀ then -ε * sg else 0) * pm1 (z e))) =
              1 + (-ε * sg) * pm1 (z e₀) := by
          rw [Finset.prod_eq_single e₀]
          · simp
          · intro e _ hne
            simp [hne]
          · intro habs
            exact absurd (Finset.mem_univ e₀) habs
        have hchi : chi (cutEdges G U) z = pm1 (z e₀) := by
          unfold chi
          rw [show cutEdges G U = S from rfl, he₀, Finset.prod_singleton]
        rw [hprod, hchi]
        change _ = 1 - ε * (sg * pm1 (z e₀))
        ring
    · have hsw : s ≤ w := hU
      have hs2 : 2 ≤ s := by omega
      have hw2 : 2 ≤ w := by omega
      have hε_ub_w : ε ≤ (1 : ℝ) / (2 : ℝ) ^ (2 * w - 3) := hεw hw2
      have hpow_le : (2 : ℝ) ^ (2 * s - 3) ≤ (2 : ℝ) ^ (2 * w - 3) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hε_ub_s : ε ≤ (1 : ℝ) / (2 : ℝ) ^ (2 * s - 3) :=
        hε_ub_w.trans (one_div_le_one_div_of_le (by positivity) hpow_le)
      let θ : ℝ := -ε * sg
      have hθ : |θ| ≤ (1 : ℝ) / (2 : ℝ) ^ (2 * s - 3) := by
        dsimp only [θ]
        rw [abs_mul, abs_neg, abs_of_pos hε_pos, abs_paritySign_eq_one, mul_one]
        exact hε_ub_s
      obtain ⟨Ds, hDs_len, hDs_eval⟩ := lemma_A2_1_of_pow2 s θ hs2 hθ
      let eEquiv : ↥S ≃ Fin s := Finset.equivFinOfCardEq (rfl : S.card = s)
      let liftTerm : NonnegProductTerm (Fin s) → NonnegProductTerm (Edge G) := fun t =>
        { eta := t.eta
          eta_nonneg := t.eta_nonneg
          beta := fun e => if he : e ∈ S then t.beta (eEquiv ⟨e, he⟩) else 0
          beta_bound := fun e => by
            split_ifs with he
            · exact t.beta_bound _
            · norm_num }
      refine ⟨⟨Ds.terms.map liftTerm⟩, ?_, ?_⟩
      · calc
          (Ds.terms.map liftTerm).length = Ds.terms.length := List.length_map _
          _ ≤ s ^ 2 := hDs_len
          _ ≤ w ^ 2 := Nat.pow_le_pow_left hU 2
          _ ≤ max 1 (w ^ 2) := le_max_right _ _
      · intro z
        let z' : Fin s → Bool := fun k => z (eEquiv.symm k).1
        have hlift_eval : ∀ t : NonnegProductTerm (Fin s),
            (liftTerm t).eval z = t.eval z' := by
          intro t
          unfold NonnegProductTerm.eval
          dsimp only [liftTerm]
          congr 1
          rw [← Finset.prod_mul_prod_compl S]
          have hcompl :
              (∏ e ∈ Sᶜ, (1 + (if he : e ∈ S then t.beta (eEquiv ⟨e, he⟩) else 0) * pm1 (z e))) =
                1 := by
            apply Finset.prod_eq_one
            intro e he
            have hnot : e ∉ S := Finset.mem_compl.mp he
            simp [hnot]
          have hSprod :
              (∏ e ∈ S, (1 + (if he : e ∈ S then t.beta (eEquiv ⟨e, he⟩) else 0) * pm1 (z e))) =
                ∏ k : Fin s, (1 + t.beta k * pm1 (z' k)) := by
            rw [← Finset.prod_coe_sort S]
            have hcongr :
                (∏ e : ↥S, (1 + (if he : e.1 ∈ S then t.beta (eEquiv ⟨e.1, he⟩) else 0) *
                    pm1 (z e.1))) =
                  ∏ e : ↥S, (1 + t.beta (eEquiv e) * pm1 (z' (eEquiv e))) := by
              refine Finset.prod_congr rfl fun e _ => ?_
              simp [e.2, z']
            rw [hcongr]
            exact Fintype.prod_equiv eEquiv
              (fun e => 1 + t.beta (eEquiv e) * pm1 (z' (eEquiv e)))
              (fun k => 1 + t.beta k * pm1 (z' k)) (fun _ => rfl)
          rw [hSprod, hcompl, mul_one]
        have hD_eq : (⟨Ds.terms.map liftTerm⟩ : NonnegProductDecomp (Edge G)).eval z = Ds.eval z' := by
          unfold NonnegProductDecomp.eval
          dsimp only
          rw [List.map_map]
          congr 1
          exact List.map_congr_left fun t _ => hlift_eval t
        have hchi : chi Finset.univ z' = chi S z := by
          unfold chi
          rw [← Finset.prod_coe_sort S]
          symm
          exact Fintype.prod_equiv eEquiv (fun e => pm1 (z e.1)) (fun k => pm1 (z' k))
            (fun e => by simp [z'])
        rw [hD_eq, hDs_eval z', hchi]
        unfold cutParityH
        change 1 + (-ε * sg) * chi S z = 1 - ε * (sg * chi (cutEdges G U) z)
        rw [show cutEdges G U = S from rfl]
        ring

theorem theorem_A2_2_cutwidth_tseitin_ub :
    ∀ {V : Type*} [DecidableEq V] [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 2)
      (Δ w : ℕ) (ε : ℝ),
      2 ≤ Fintype.card V →
      G.Connected →
      (∀ u : V, G.degree u ≤ Δ) →
      (∑ u : V, c u) = 1 →
      ∀ (v : Fin (Fintype.card V) ≃ V),
        (∀ i : Fin (Fintype.card V), (cutEdges G (prefVerts v i)).card ≤ w) →
        0 < ε →
        ε ≤ 1 →
        (2 ≤ w → ε ≤ (1 : ℝ) / (2 : ℝ) ^ (2 * w - 3)) →
        ∃ D : NonnegProductDecomp (Edge G),
          (∀ z : Edge G → Bool, D.eval z = tseitinShift G c ε z) ∧
          D.terms.length ≤ 2 ^ (Δ - 1) * Fintype.card V * max 1 (w ^ 2) := by
  intro V _ _ G _ c Δ w ε _hn _hconn hdeg hodd v hw hε_pos hε1 hεw
  have hpiece : ∀ i : Fin (Fintype.card V),
      ∃ P : NonnegProductDecomp (Edge G),
        P.terms.length ≤ 2 ^ (Δ - 1) * max 1 (w ^ 2) ∧
        ∀ z : Edge G → Bool,
          P.eval z = vertexViol G c (v i) z * (1 - ε * cutParityH G c (prefVerts v i) z) := by
    intro i
    obtain ⟨Bi, hBi_eval, hBi_len, _⟩ := vertexViol_decomp G c (v i)
    obtain ⟨Hi, hHi_len, hHi_eval⟩ :=
      one_sub_eps_cutParityH_decomp G c (prefVerts v i) w ε (hw i) hε_pos hε1 hεw
    refine ⟨Bi.mul Hi, ?_, ?_⟩
    · rw [NonnegProductDecomp.mul_length]
      have hBi_le : Bi.terms.length ≤ 2 ^ (Δ - 1) :=
        hBi_len.trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_right (hdeg (v i)) 1))
      exact Nat.mul_le_mul hBi_le hHi_len
    · intro z
      rw [NonnegProductDecomp.mul_eval, hBi_eval z, hHi_eval z]
  let P : Fin (Fintype.card V) → NonnegProductDecomp (Edge G) :=
    fun i => Classical.choose (hpiece i)
  have hP_len : ∀ i : Fin (Fintype.card V),
      (P i).terms.length ≤ 2 ^ (Δ - 1) * max 1 (w ^ 2) :=
    fun i => (Classical.choose_spec (hpiece i)).1
  have hP_eval : ∀ (i : Fin (Fintype.card V)) (z : Edge G → Bool),
      (P i).eval z = vertexViol G c (v i) z * (1 - ε * cutParityH G c (prefVerts v i) z) :=
    fun i => (Classical.choose_spec (hpiece i)).2
  let D : NonnegProductDecomp (Edge G) := sumDecomp (List.ofFn P)
  refine ⟨D, ?_, ?_⟩
  · intro z
    dsimp only [D]
    rw [sumDecomp_eval, List.map_ofFn, list_sum_ofFn]
    simp only [Function.comp_apply]
    have hsum :
        (∑ i : Fin (Fintype.card V), (P i).eval z) =
          ∑ i : Fin (Fintype.card V),
            vertexViol G c (v i) z * (1 - ε * cutParityH G c (prefVerts v i) z) :=
      Finset.sum_congr rfl fun i _ => hP_eval i z
    rw [hsum, ← (lemma_3_27_tseitin_telescoping G c v ε z hodd).2]
  · dsimp only [D]
    rw [sumDecomp_length, List.map_ofFn, list_sum_nat_ofFn]
    simp only [Function.comp_apply]
    calc
      (∑ i : Fin (Fintype.card V), (P i).terms.length)
        ≤ ∑ _i : Fin (Fintype.card V), 2 ^ (Δ - 1) * max 1 (w ^ 2) :=
            Finset.sum_le_sum fun i _ => hP_len i
      _ = Fintype.card V * (2 ^ (Δ - 1) * max 1 (w ^ 2)) := by
            simp [smul_eq_mul]
      _ = 2 ^ (Δ - 1) * Fintype.card V * max 1 (w ^ 2) := by ring

end CutwidthTseitin

/-! ## Section 4: Corollary A2.3 — Exact `2^(-Θ(n))` Phase-Transition Scale -/

section PhaseTransitionScale

theorem corollary_A2_3_phase_transition_scale :
    ∀ {V : Type*} [DecidableEq V] [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 2)
      (Δ k w : ℕ) (h : ℝ),
      2 ≤ Fintype.card V →
      3 ≤ k →
      G.Connected →
      IsKEdgeConnected G k →
      (∀ u : V, G.degree u ≤ Δ) →
      0 < h →
      (∀ S : Finset V, 0 < S.card → 2 * S.card ≤ Fintype.card V →
        h * (S.card : ℝ) ≤ ((cutEdges G S).card : ℝ)) →
      2 * (Δ : ℝ) < h * (Fintype.card V : ℝ) →
      (∑ u : V, c u) = 1 →
      ∀ (v : Fin (Fintype.card V) ≃ V),
        (∀ i : Fin (Fintype.card V), (cutEdges G (prefVerts v i)).card ≤ w) →
        let c₁ : ℝ := (1 - 2 / (k : ℝ)) * h / 2
        0 < c₁ ∧
        (∀ (δ ε : ℝ) (D : NonnegProductDecomp (Edge G)),
          0 < ε →
          ε ≤ 1 →
          (2 : ℝ) ^ (-(c₁ - δ) * (Fintype.card V : ℝ)) ≤ ε →
          (∀ z : Edge G → Bool, D.eval z = tseitinShift G c ε z) →
          (1 / (Fintype.card V : ℝ)) * (2 : ℝ) ^ (δ * (Fintype.card V : ℝ)) ≤
            (D.terms.length : ℝ)) ∧
        (∀ (ε : ℝ),
          0 < ε →
          ε ≤ min (1 : ℝ) ((1 : ℝ) / (2 : ℝ) ^ (2 * w - 3)) →
          ∃ D : NonnegProductDecomp (Edge G),
            (∀ z : Edge G → Bool, D.eval z = tseitinShift G c ε z) ∧
            D.terms.length ≤ 2 ^ (Δ - 1) * Fintype.card V * max 1 (w ^ 2)) := by
  intro V _ _ G _ c Δ k w h hn hk hconn hkconn hdeg hh hexp hΔh hodd v hw
  dsimp only
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hcoeff_pos : 0 < 1 - 2 / (k : ℝ) := by
    have : 2 / (k : ℝ) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hc1_pos : 0 < (1 - 2 / (k : ℝ)) * h / 2 := by positivity
  refine ⟨hc1_pos, ?_, ?_⟩
  · intro δ ε D hε_pos hε1 hε_lb hD
    let d : ℕ := Nat.ceil (h * (Fintype.card V : ℝ) / 2) - 1
    have hΔ_lt_half : (Δ : ℝ) < h * (Fintype.card V : ℝ) / 2 := by linarith
    have hΔ_add_le : Δ + 1 ≤ Nat.ceil (h * (Fintype.card V : ℝ) / 2) :=
      Nat.add_one_le_ceil_iff.mpr hΔ_lt_half
    have hΔ_le_d : Δ ≤ d := by dsimp only [d]; omega
    have hd_succ : d + 1 = Nat.ceil (h * (Fintype.card V : ℝ) / 2) := by dsimp only [d]; omega
    have hdeg_d : ∀ u : V, G.degree u ≤ d := fun u => (hdeg u).trans hΔ_le_d
    have hd_lt : (d : ℝ) < h * (Fintype.card V : ℝ) / 2 := by
      have hceq := (Nat.ceil_eq_iff (by omega : d + 1 ≠ 0)).mp hd_succ.symm
      simpa using hceq.1
    have hdh : 2 * (d : ℝ) < h * (Fintype.card V : ℝ) := by linarith
    have hA1 := theorem_A1_tseitin_lb G c d k h ε D hn hk hconn hkconn hdeg_d
      hh hexp hdh hε_pos hε1 hodd hD
    have hd_ceil_le : h * (Fintype.card V : ℝ) / 2 ≤ ((d + 1 : ℕ) : ℝ) := by
      rw [hd_succ]
      exact Nat.le_ceil _
    have hexp_le :
        (1 - 2 / (k : ℝ)) * h / 2 * (Fintype.card V : ℝ) ≤
          (1 - 2 / (k : ℝ)) * ((d + 1 : ℕ) : ℝ) := by
      calc
        (1 - 2 / (k : ℝ)) * h / 2 * (Fintype.card V : ℝ)
          = (1 - 2 / (k : ℝ)) * (h * (Fintype.card V : ℝ) / 2) := by ring
        _ ≤ (1 - 2 / (k : ℝ)) * ((d + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hd_ceil_le hcoeff_pos.le
    have hpow_le :
        (2 : ℝ) ^ ((1 - 2 / (k : ℝ)) * h / 2 * (Fintype.card V : ℝ)) ≤
          (2 : ℝ) ^ ((1 - 2 / (k : ℝ)) * ((d + 1 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    have hn_real : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    have hn_pos : 0 < (Fintype.card V : ℝ) := by linarith
    have hM_pos : 0 < (Fintype.card V : ℝ) - ε := by linarith
    have hM_le : (Fintype.card V : ℝ) - ε ≤ (Fintype.card V : ℝ) := by linarith
    have hdiv_le :
        (2 : ℝ) ^ (-((1 - 2 / (k : ℝ)) * h / 2 - δ) * (Fintype.card V : ℝ)) /
            (Fintype.card V : ℝ) ≤
          ε / ((Fintype.card V : ℝ) - ε) := by
      calc
        (2 : ℝ) ^ (-((1 - 2 / (k : ℝ)) * h / 2 - δ) * (Fintype.card V : ℝ)) /
            (Fintype.card V : ℝ)
          ≤ ε / (Fintype.card V : ℝ) := div_le_div_of_nonneg_right hε_lb hn_pos.le
        _ ≤ ε / ((Fintype.card V : ℝ) - ε) :=
            div_le_div_of_nonneg_left hε_pos.le hM_pos hM_le
    have hprod_exp :
        (2 : ℝ) ^ (-((1 - 2 / (k : ℝ)) * h / 2 - δ) * (Fintype.card V : ℝ)) *
            (2 : ℝ) ^ ((1 - 2 / (k : ℝ)) * h / 2 * (Fintype.card V : ℝ)) =
          (2 : ℝ) ^ (δ * (Fintype.card V : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      ring
    calc
      (1 / (Fintype.card V : ℝ)) * (2 : ℝ) ^ (δ * (Fintype.card V : ℝ))
        = ((2 : ℝ) ^ (-((1 - 2 / (k : ℝ)) * h / 2 - δ) * (Fintype.card V : ℝ)) /
              (Fintype.card V : ℝ)) *
            (2 : ℝ) ^ ((1 - 2 / (k : ℝ)) * h / 2 * (Fintype.card V : ℝ)) := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, hprod_exp, one_mul]
      _ ≤ (ε / ((Fintype.card V : ℝ) - ε)) *
            (2 : ℝ) ^ ((1 - 2 / (k : ℝ)) * h / 2 * (Fintype.card V : ℝ)) :=
          mul_le_mul_of_nonneg_right hdiv_le (by positivity)
      _ ≤ (ε / ((Fintype.card V : ℝ) - ε)) *
            (2 : ℝ) ^ ((1 - 2 / (k : ℝ)) * ((d + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_le (div_nonneg hε_pos.le hM_pos.le)
      _ ≤ (D.terms.length : ℝ) := hA1
  · intro ε hε_pos hε_ub
    exact theorem_A2_2_cutwidth_tseitin_ub G c Δ w ε hn hconn hdeg hodd v hw
      hε_pos (hε_ub.trans (min_le_left _ _)) (fun _ => hε_ub.trans (min_le_right _ _))

end PhaseTransitionScale

end AMCTseitinThreshold

