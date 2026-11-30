import AMCTseitinThreshold.AMCModel
import AMCTseitinThreshold.AMCChebyshevUpperBound
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Derivative

/-!
# AMCTseitinThreshold.AMCWeakParityRank: Weak-Parity Bias Threshold, Chen-Moitra Upgrade & Hermite Rank Barriers

## Mathematical Context
- **`arXiv:2611.01055v1` / `ECCC TR26-305` (Fedor Part, *Nonnegative Rank Bounds for the Algebraic Monotone Calculus*):**
  - `§5 OP #3b`: Weak-parity nonnegative product rank $R_{\min}(s, \theta)$ for $1 + \theta \chi_{\mathrm{univ}}$.
  - Theorem B1 (`theorem_B1_weak_parity_bias_lb`): bias-vs-rank lower bound
    $\frac{|\theta|}{1 + |\theta|} 2^s \le R_{\min}(s, \theta)$.
  - Chen–Moitra (STOC 2019, `arXiv:1803.06521v2`, `Theorem 4.1`) upgrade (`corollary_B1_chen_moitra_upgrade`):
    unconditional normalized distribution $p(z)$ at $s = \lfloor \sqrt{k} \rfloor$ with $\le k$
    product terms and TV distance $\theta / 2 = 2^{-(2s - 2)}$, surpassing
    $(2k)^{-\sqrt{k}} / 4$ (with $(2k)^{-\sqrt{k}} / 4 < 2^{-(2s - 1)}$) unconditionally for all
    $k \ge 4$ without any $s + 1$ primality hypothesis.
  - Theorem B2(1) (`theorem_B2_1_subspace_splitting_lb`): linear-algebraic subspace-splitting
    lower bound $2s - 2 \le R_{\min}(s, \theta)$ for all $s \ge 2$ and $\theta \ne 0$.
  - Theorem B2(2) (`theorem_B2_2_rmin_4_exact`): exact matching 6-term witness at $s = 4$
    with $\theta = 1 / 343$, establishing $R_{\min}(4, 1/343) = 6$.
  - Theorem B2(3) (`theorem_B2_3_symmetric_1spike_hermite_barrier`): symmetric 1-spike
    Hermite moment barrier giving $\ge (s^2 - 2s + 4)/2$ (even $s$) and $\ge (s^2 - s + 2)/2$
    (odd $s$), plus tight 11-term rational witness at $s = 5$ (`theorem_B2_3_s5_tight_witness`).
-/

namespace AMCTseitinThreshold

open Finset

/-! ## Section 1: Fourier Moments of `NonnegProductDecomp` & Theorem B1 -/

section WeakParityBias

lemma abs_chi {ι : Type*} [DecidableEq ι] (α : Finset ι) (z : ι → Bool) :
    |chi α z| = 1 := by
  unfold chi
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one fun i _ => abs_pm1 (z i)

lemma fourierCoeff_term {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : NonnegProductTerm ι) (α : Finset ι) :
    fourierCoeff t.eval α = t.eta * ∏ i ∈ α, t.beta i := by
  have heq : t.eval = fun z => t.eta * ∏ i : ι, (1 + t.beta i * pm1 (z i)) := by
    funext z
    rfl
  rw [heq, fourierCoeff_smul, fourierCoeff_prod_one_add]

lemma fourierCoeff_list_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ts : List (NonnegProductTerm ι)) (α : Finset ι) :
    fourierCoeff (fun z => (ts.map (fun t => t.eval z)).sum) α =
      (ts.map (fun t => t.eta * ∏ i ∈ α, t.beta i)).sum := by
  induction ts with
  | nil =>
    simp [fourierCoeff_const]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [fourierCoeff_add, fourierCoeff_term, ih]

lemma fourierCoeff_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : NonnegProductDecomp ι) (α : Finset ι) :
    fourierCoeff D.eval α = (D.terms.map (fun t => t.eta * ∏ i ∈ α, t.beta i)).sum :=
  fourierCoeff_list_sum D.terms α

lemma fourierCoeff_weakParity {s : ℕ} (hs : 1 ≤ s) (θ : ℝ) (D : NonnegProductDecomp (Fin s))
    (heval : ∀ z : Fin s → Bool, D.eval z = 1 + θ * chi Finset.univ z) (α : Finset (Fin s)) :
    fourierCoeff D.eval α =
      if α = ∅ then 1 else if α = Finset.univ then θ else 0 := by
  have hfun : D.eval = fun z => 1 + θ * chi Finset.univ z := funext heval
  have huniv_ne : (Finset.univ : Finset (Fin s)) ≠ ∅ := by
    intro h
    have hmem : (⟨0, hs⟩ : Fin s) ∈ (∅ : Finset (Fin s)) := h ▸ Finset.mem_univ _
    simp at hmem
  rw [hfun, fourierCoeff_add, fourierCoeff_const, fourierCoeff_smul, fourierCoeff_chi]
  by_cases h0 : α = ∅
  · subst h0
    simp [huniv_ne.symm]
  · by_cases hu : α = Finset.univ
    · subst hu
      simp [huniv_ne]
    · simp [h0, hu]

private lemma abs_list_map_sum_le {α : Type*} (l : List α) (f : α → ℝ) :
    |(l.map f).sum| ≤ (l.map (fun x => |f x|)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (by linarith)

private lemma list_map_sum_le_length_mul {α : Type*} (l : List α) (f : α → ℝ) (M : ℝ)
    (hM : ∀ x ∈ l, f x ≤ M) :
    (l.map f).sum ≤ (l.length : ℝ) * M := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hx : f x ≤ M := hM x (List.mem_cons_self ..)
    have hxs : (xs.map f).sum ≤ (xs.length : ℝ) * M :=
      ih fun y hy => hM y (List.mem_cons_of_mem _ hy)
    linarith

private lemma list_map_mul_const {α : Type*} (c : ℝ) (l : List α) (f : α → ℝ) :
    c * (l.map f).sum = (l.map (fun x => c * f x)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, ih]

/-- **Theorem B1 (`arXiv:2611.01055v1` §5 OP #3b):** Bias-vs-rank lower bound for weak parity:
    `(|θ| / (1 + |θ|)) * 2^s ≤ D.terms.length`. -/
theorem theorem_B1_weak_parity_bias_lb :
    ∀ (s : ℕ) (θ : ℝ) (D : NonnegProductDecomp (Fin s)),
      1 ≤ s → |θ| ≤ 1 →
      (∀ z : Fin s → Bool, D.eval z = 1 + θ * chi Finset.univ z) →
      |θ| / (1 + |θ|) * (2 : ℝ) ^ s ≤ (D.terms.length : ℝ) := by
  intro s θ D hs _hθ heval
  have huniv_ne : (Finset.univ : Finset (Fin s)) ≠ ∅ := by
    intro h
    have hmem : (⟨0, hs⟩ : Fin s) ∈ (∅ : Finset (Fin s)) := h ▸ Finset.mem_univ _
    simp at hmem
  have hfc : fourierCoeff D.eval Finset.univ = θ := by
    rw [fourierCoeff_weakParity hs θ D heval Finset.univ]
    simp [huniv_ne]
  have hθ_sum : θ = (D.terms.map (fun t => t.eta * ∏ i : Fin s, t.beta i)).sum := by
    rw [← hfc, fourierCoeff_decomp]
  have hθ_abs : |θ| ≤ (D.terms.map (fun t => t.eta * ∏ i : Fin s, |t.beta i|)).sum := by
    rw [hθ_sum]
    refine (abs_list_map_sum_le D.terms _).trans_eq ?_
    congr 1
    refine List.map_congr_left fun t _ => ?_
    rw [abs_mul, abs_of_nonneg t.eta_nonneg, Finset.abs_prod]
  have hM : ∀ z : Fin s → Bool, D.eval z ≤ 1 + |θ| := by
    intro z
    rw [heval z]
    have hchi : |θ * chi Finset.univ z| = |θ| := by
      rw [abs_mul, abs_chi, mul_one]
    linarith [le_abs_self (θ * chi Finset.univ z)]
  have hterm_le : ∀ t ∈ D.terms,
      (2 : ℝ) ^ s * (t.eta * ∏ i : Fin s, |t.beta i|) ≤ 1 + |θ| := by
    intro t ht
    have hdom := modal_domination D (1 + |θ|) hM t ht
    have hpow : (2 : ℝ) ^ s * (t.eta * ∏ i : Fin s, |t.beta i|) =
        t.eta * ∏ i : Fin s, (2 * |t.beta i|) := by
      have h2 : (2 : ℝ) ^ s = ∏ _i : Fin s, (2 : ℝ) := by simp
      rw [h2, mul_left_comm, ← Finset.prod_mul_distrib]
    have hprod : ∏ i : Fin s, (2 * |t.beta i|) ≤ ∏ i : Fin s, (1 + |t.beta i|) := by
      refine Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => ?_)
      linarith [t.beta_bound i]
    exact hpow.le.trans ((mul_le_mul_of_nonneg_left hprod t.eta_nonneg).trans hdom)
  have hscaled : (2 : ℝ) ^ s * |θ| ≤ (D.terms.length : ℝ) * (1 + |θ|) := by
    calc
      (2 : ℝ) ^ s * |θ|
        ≤ (2 : ℝ) ^ s * (D.terms.map (fun t => t.eta * ∏ i : Fin s, |t.beta i|)).sum :=
          mul_le_mul_of_nonneg_left hθ_abs (by positivity)
      _ = (D.terms.map (fun t => (2 : ℝ) ^ s * (t.eta * ∏ i : Fin s, |t.beta i|))).sum :=
          list_map_mul_const _ _ _
      _ ≤ (D.terms.length : ℝ) * (1 + |θ|) :=
          list_map_sum_le_length_mul D.terms _ (1 + |θ|) hterm_le
  have hden_pos : 0 < 1 + |θ| := by linarith [abs_nonneg θ]
  have hdiv : |θ| / (1 + |θ|) * (2 : ℝ) ^ s = ((2 : ℝ) ^ s * |θ|) / (1 + |θ|) := by ring
  rw [hdiv, div_le_iff₀ hden_pos]
  exact hscaled

end WeakParityBias

/-! ## Section 2: Chen–Moitra (STOC 2019) Upgrade & Crossover Threshold -/

section ChenMoitraUpgrade

/-- **Chen–Moitra (STOC 2019, `arXiv:1803.06521v2`, `Theorem 4.1`) Upgrade (`corollary_B1_chen_moitra_upgrade`):**
    1. Unconditional for all `k ≥ 4` (no `s + 1` primality hypothesis): at `s = Nat.sqrt k`,
       `lemma_A2_1_of_pow2` yields a `NonnegProductDecomp (Fin s)` of length `≤ k` whose
       normalization `p z = D.eval z / 2^s` is a probability distribution with total variation
       distance `θ / 2 = 2^(2 - 2s)` and `θ / 4 = 2^(1 - 2s)`.
    2. Unconditional `Theorem 4.1` bound: for all `k ≥ 4`,
       `(2k)^(-√k) / 4 < 2^(-(2 ⌊√k⌋ - 1))`. -/
theorem corollary_B1_chen_moitra_upgrade :
    (∀ (k : ℕ), 4 ≤ k →
      let s := Nat.sqrt k
      let θ : ℝ := (1 : ℝ) / (2 : ℝ) ^ (2 * s - 3)
      ∃ D : NonnegProductDecomp (Fin s),
        D.terms.length ≤ k ∧
        (∀ z : Fin s → Bool, D.eval z = 1 + θ * chi Finset.univ z) ∧
        let p : (Fin s → Bool) → ℝ := fun z => D.eval z / (2 : ℝ) ^ s
        (∀ z, 0 ≤ p z) ∧
        (∑ z, p z) = 1 ∧
        (1 / 2 : ℝ) * ∑ z, |p z - 1 / (2 : ℝ) ^ s| = θ / 2 ∧
        θ / 4 = (1 : ℝ) / (2 : ℝ) ^ (2 * s - 1)) ∧
    (∀ (k : ℕ), 4 ≤ k →
      (2 * (k : ℝ)) ^ (-(Real.sqrt (k : ℝ))) / 4 < (1 : ℝ) / (2 : ℝ) ^ (2 * Nat.sqrt k - 1)) := by
  constructor
  · intro k hk
    dsimp only
    set s := Nat.sqrt k
    set θ : ℝ := (1 : ℝ) / (2 : ℝ) ^ (2 * s - 3)
    have hs2 : 2 ≤ s := by
      change 2 ≤ Nat.sqrt k
      exact Nat.le_sqrt.mpr (by omega)
    have hs_sq : s ^ 2 ≤ k := Nat.sqrt_le' k
    have hθ_nonneg : 0 ≤ θ := by positivity
    have hθ_abs : |θ| ≤ (1 : ℝ) / (2 : ℝ) ^ (2 * s - 3) := by
      rw [abs_of_nonneg hθ_nonneg]
    obtain ⟨D, hlen, heval⟩ := lemma_A2_1_of_pow2 s θ hs2 hθ_abs
    refine ⟨D, hlen.trans hs_sq, heval, ?_⟩
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
    have hpow_ne : (2 : ℝ) ^ s ≠ 0 := hpow_pos.ne'
    have hcard : (Finset.univ : Finset (Fin s → Bool)).card = 2 ^ s := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have huniv_ne : (Finset.univ : Finset (Fin s)) ≠ ∅ := by
      intro h
      have hmem : (⟨0, by omega⟩ : Fin s) ∈ (∅ : Finset (Fin s)) := h ▸ Finset.mem_univ _
      simp at hmem
    have hsum_chi : ∑ z : Fin s → Bool, chi Finset.univ z = 0 := by
      rw [sum_chi_eq]
      simp [huniv_ne]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z
      exact div_nonneg (D.eval_nonneg z) hpow_pos.le
    · calc
        ∑ z : Fin s → Bool, D.eval z / (2 : ℝ) ^ s
          = ∑ z : Fin s → Bool, ((1 : ℝ) / (2 : ℝ) ^ s + (θ / (2 : ℝ) ^ s) * chi Finset.univ z) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [heval z]
            ring
        _ = (∑ _z : Fin s → Bool, (1 : ℝ) / (2 : ℝ) ^ s) +
              (θ / (2 : ℝ) ^ s) * ∑ z : Fin s → Bool, chi Finset.univ z := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ = ((Finset.univ : Finset (Fin s → Bool)).card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ s) +
              (θ / (2 : ℝ) ^ s) * 0 := by
            rw [Finset.sum_const, nsmul_eq_mul, hsum_chi]
        _ = 1 := by
            rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
            field_simp [hpow_ne]
            ring
    · have hterm_abs : ∀ z : Fin s → Bool,
          |D.eval z / (2 : ℝ) ^ s - 1 / (2 : ℝ) ^ s| = θ / (2 : ℝ) ^ s := by
        intro z
        have hsub : D.eval z / (2 : ℝ) ^ s - 1 / (2 : ℝ) ^ s =
            (θ / (2 : ℝ) ^ s) * chi Finset.univ z := by
          rw [heval z]
          ring
        rw [hsub, abs_mul, abs_chi, mul_one, abs_of_nonneg (div_nonneg hθ_nonneg hpow_pos.le)]
      calc
        (1 / 2 : ℝ) * ∑ z : Fin s → Bool, |D.eval z / (2 : ℝ) ^ s - 1 / (2 : ℝ) ^ s|
          = (1 / 2 : ℝ) * ∑ _z : Fin s → Bool, (θ / (2 : ℝ) ^ s) := by
            congr 1
            exact Finset.sum_congr rfl fun z _ => hterm_abs z
        _ = (1 / 2 : ℝ) * (((Finset.univ : Finset (Fin s → Bool)).card : ℝ) * (θ / (2 : ℝ) ^ s)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = θ / 2 := by
            rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
            field_simp [hpow_ne]
    · have hexp : 2 * s - 1 = (2 * s - 3) + 2 := by omega
      rw [hexp, pow_add]
      dsimp only [θ]
      norm_num
      ring
  · intro k hk
    have hs2 : 2 ≤ Nat.sqrt k := Nat.le_sqrt.mpr (by omega)
    set r : ℝ := Real.sqrt (k : ℝ)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hk_pos
    have hns_le_r : (Nat.sqrt k : ℝ) ≤ r := by
      have hsq : (Nat.sqrt k : ℝ) ^ 2 ≤ r ^ 2 := by
        rw [Real.sq_sqrt hk_pos.le, ← Nat.cast_pow]
        exact (Nat.cast_le (α := ℝ)).mpr (Nat.sqrt_le' k)
      nlinarith [(Nat.cast_nonneg (α := ℝ) (Nat.sqrt k)), hr_pos]
    have hpow_lt1 : (2 : ℝ) ^ (2 * Nat.sqrt k - 1) < (2 : ℝ) ^ (2 * Nat.sqrt k) := by
      refine pow_lt_pow_right₀ (by norm_num) (by omega)
    have hpow_le2 : (2 : ℝ) ^ (2 * Nat.sqrt k) ≤ (2 : ℝ) ^ (2 * r) := by
      rw [← Real.rpow_natCast (2 : ℝ) (2 * Nat.sqrt k)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [Nat.cast_mul, Nat.cast_ofNat]
      linarith
    have hpow_eq3 : (2 : ℝ) ^ (2 * r) = (4 : ℝ) ^ r := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h4, ← Real.rpow_mul (by norm_num)]
    have hpow_lt4 : (4 : ℝ) ^ r < (2 * (k : ℝ)) ^ r := by
      have h4_lt : (4 : ℝ) < 2 * (k : ℝ) := by
        have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      exact Real.rpow_lt_rpow (by norm_num) h4_lt hr_pos
    have hrpow_pos : (0 : ℝ) < (2 * (k : ℝ)) ^ r := by positivity
    have hpow_lt5 : (2 * (k : ℝ)) ^ r < 4 * (2 * (k : ℝ)) ^ r := by linarith
    have hmain : (2 : ℝ) ^ (2 * Nat.sqrt k - 1) < 4 * (2 * (k : ℝ)) ^ r :=
      hpow_lt1.trans (hpow_le2.trans_lt (hpow_eq3 ▸ (hpow_lt4.trans hpow_lt5)))
    have hneg : (2 * (k : ℝ)) ^ (-r) / 4 = 1 / (4 * (2 * (k : ℝ)) ^ r) := by
      rw [Real.rpow_neg (by positivity), div_eq_mul_inv, one_div, mul_inv_rev]
    rw [hneg]
    exact one_div_lt_one_div_of_lt (by positivity) hmain

end ChenMoitraUpgrade

/-! ## Section 3: Weighted Orthogonality, Subspace Splitting & Theorem B2(1) -/

section SubspaceSplitting

/-- Weighted dot product `⟨f, g⟩_w = ∑ j, w j * f j * g j`. -/
noncomputable def wDot {α : Type*} [Fintype α] (w f g : α → ℝ) : ℝ :=
  ∑ j : α, w j * f j * g j

lemma wDot_symm {α : Type*} [Fintype α] (w f g : α → ℝ) :
    wDot w f g = wDot w g f := by
  unfold wDot
  refine Finset.sum_congr rfl fun j _ => by ring

lemma wDot_add_left {α : Type*} [Fintype α] (w f₁ f₂ g : α → ℝ) :
    wDot w (f₁ + f₂) g = wDot w f₁ g + wDot w f₂ g := by
  unfold wDot
  simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma wDot_add_right {α : Type*} [Fintype α] (w f g₁ g₂ : α → ℝ) :
    wDot w f (g₁ + g₂) = wDot w f g₁ + wDot w f g₂ := by
  rw [wDot_symm, wDot_add_left, wDot_symm w g₁ f, wDot_symm w g₂ f]

lemma wDot_smul_left {α : Type*} [Fintype α] (w : α → ℝ) (c : ℝ) (f g : α → ℝ) :
    wDot w (c • f) g = c * wDot w f g := by
  unfold wDot
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma wDot_smul_right {α : Type*} [Fintype α] (w : α → ℝ) (c : ℝ) (f g : α → ℝ) :
    wDot w f (c • g) = c * wDot w f g := by
  rw [wDot_symm, wDot_smul_left, wDot_symm]

lemma wDot_zero_left {α : Type*} [Fintype α] (w g : α → ℝ) :
    wDot w 0 g = 0 := by
  simp [wDot]

lemma wDot_zero_right {α : Type*} [Fintype α] (w f : α → ℝ) :
    wDot w f 0 = 0 := by
  simp [wDot]

lemma wDot_self_eq_zero {α : Type*} [Fintype α] {w : α → ℝ}
    (hw : ∀ j, 0 < w j) {f : α → ℝ} (hf : wDot w f f = 0) : f = 0 := by
  have hnonneg : ∀ j ∈ (Finset.univ : Finset α), 0 ≤ w j * f j * f j := fun j _ => by
    have : 0 ≤ f j * f j := mul_self_nonneg (f j)
    nlinarith [hw j]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hf
  funext j
  have hj : w j * (f j * f j) = 0 := by
    have h0 := hzero j (Finset.mem_univ j)
    linarith
  have hsq : f j * f j = 0 := (mul_eq_zero.mp hj).resolve_left (hw j).ne'
  exact mul_self_eq_zero.mp hsq

/-- Two subspaces of `α → ℝ` are orthogonal under the positive weight `w`. -/
def WOrth {α : Type*} [Fintype α] (w : α → ℝ) (U₁ U₂ : Submodule ℝ (α → ℝ)) : Prop :=
  ∀ f ∈ U₁, ∀ g ∈ U₂, wDot w f g = 0

lemma WOrth.symm {α : Type*} [Fintype α] {w : α → ℝ} {U₁ U₂ : Submodule ℝ (α → ℝ)}
    (h : WOrth w U₁ U₂) : WOrth w U₂ U₁ := by
  intro g hg f hf
  rw [wDot_symm]
  exact h f hf g hg

lemma WOrth.inf_eq_bot {α : Type*} [Fintype α] {w : α → ℝ} (hw : ∀ j, 0 < w j)
    {U₁ U₂ : Submodule ℝ (α → ℝ)} (h : WOrth w U₁ U₂) : U₁ ⊓ U₂ = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_inf] at hf
  rw [Submodule.mem_bot]
  exact wDot_self_eq_zero hw (h f hf.1 f hf.2)

lemma WOrth.finrank_sup {α : Type*} [Fintype α] {w : α → ℝ} (hw : ∀ j, 0 < w j)
    {U₁ U₂ : Submodule ℝ (α → ℝ)} (h : WOrth w U₁ U₂) :
    Module.finrank ℝ ↥(U₁ ⊔ U₂) = Module.finrank ℝ U₁ + Module.finrank ℝ U₂ := by
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
  rw [h.inf_eq_bot hw] at hdim
  simpa using hdim

lemma WOrth.sup_left {α : Type*} [Fintype α] {w : α → ℝ} {U₁ U₂ V : Submodule ℝ (α → ℝ)}
    (h₁ : WOrth w U₁ V) (h₂ : WOrth w U₂ V) : WOrth w (U₁ ⊔ U₂) V := by
  intro f hf g hg
  rcases Submodule.mem_sup.mp hf with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
  rw [wDot_add_left, h₁ u₁ hu₁ g hg, h₂ u₂ hu₂ g hg, add_zero]

lemma WOrth.span_left {α : Type*} [Fintype α] {w : α → ℝ} {s : Set (α → ℝ)}
    {V : Submodule ℝ (α → ℝ)} (h : ∀ x ∈ s, ∀ g ∈ V, wDot w x g = 0) :
    WOrth w (Submodule.span ℝ s) V := by
  intro f hf g hg
  induction hf using Submodule.span_induction with
  | mem x hx => exact h x hx g hg
  | zero => exact wDot_zero_left w g
  | add x y _ _ ihx ihy => rw [wDot_add_left, ihx, ihy, add_zero]
  | smul c x _ ihx => rw [wDot_smul_left, ihx, mul_zero]

lemma WOrth.span_span {α : Type*} [Fintype α] {w : α → ℝ} {s t : Set (α → ℝ)}
    (h : ∀ x ∈ s, ∀ y ∈ t, wDot w x y = 0) :
    WOrth w (Submodule.span ℝ s) (Submodule.span ℝ t) := by
  refine WOrth.span_left fun x hx g hg => ?_
  induction hg using Submodule.span_induction with
  | mem y hy => exact h x hx y hy
  | zero => exact wDot_zero_right w x
  | add y₁ y₂ _ _ ihy₁ ihy₂ => rw [wDot_add_right, ihy₁, ihy₂, add_zero]
  | smul c y _ ihy => rw [wDot_smul_right, ihy, mul_zero]

/-- Four pairwise `wDot`-orthogonal subspaces have total `finrank ≤ Fintype.card α`. -/
lemma finrank_sup4_le_card {α : Type*} [Fintype α] {w : α → ℝ} (hw : ∀ j, 0 < w j)
    {U₁ U₂ U₃ U₄ : Submodule ℝ (α → ℝ)}
    (h12 : WOrth w U₁ U₂) (h13 : WOrth w U₁ U₃) (h14 : WOrth w U₁ U₄)
    (h23 : WOrth w U₂ U₃) (h24 : WOrth w U₂ U₄) (h34 : WOrth w U₃ U₄) :
    Module.finrank ℝ U₁ + Module.finrank ℝ U₂ + Module.finrank ℝ U₃ + Module.finrank ℝ U₄ ≤
      Fintype.card α := by
  have d12 := h12.finrank_sup hw
  have d123 := (h13.sup_left h23).finrank_sup hw
  have d1234 := ((h14.sup_left h24).sup_left h34).finrank_sup hw
  have hle : Module.finrank ℝ ↥(((U₁ ⊔ U₂) ⊔ U₃) ⊔ U₄) ≤ Module.finrank ℝ (α → ℝ) :=
    Submodule.finrank_le _
  rw [Module.finrank_fintype_fun_eq_card] at hle
  omega

/-- Indices of terms in `D` with strictly positive coefficient `η > 0`. -/
def PosIdx {ι : Type*} [Fintype ι] (D : NonnegProductDecomp ι) : Type :=
  {j : Fin D.terms.length // 0 < (D.terms.get j).eta}

noncomputable instance instFintypePosIdx {ι : Type*} [Fintype ι] (D : NonnegProductDecomp ι) :
    Fintype (PosIdx D) :=
  letI := Classical.decPred (fun j : Fin D.terms.length => 0 < (D.terms.get j).eta)
  Subtype.fintype _

lemma card_posIdx_le {ι : Type*} [Fintype ι] (D : NonnegProductDecomp ι) :
    Fintype.card (PosIdx D) ≤ D.terms.length := by
  have h := Fintype.card_le_of_injective (Subtype.val : PosIdx D → Fin D.terms.length)
    Subtype.coe_injective
  exact h.trans_eq (Fintype.card_fin _)

/-- Positive weights `w j = (D.terms.get j.1).eta` on `PosIdx D`. -/
noncomputable def posWeight {ι : Type*} [Fintype ι] (D : NonnegProductDecomp ι)
    (j : PosIdx D) : ℝ :=
  (D.terms.get j.1).eta

lemma posWeight_pos {ι : Type*} [Fintype ι] (D : NonnegProductDecomp ι) :
    ∀ j : PosIdx D, 0 < posWeight D j :=
  fun j => j.2

/-- Monomial vector `(∏ i ∈ S, β_{j, i})_{j ∈ PosIdx D}`. -/
noncomputable def monoVec {ι : Type*} [Fintype ι] (D : NonnegProductDecomp ι)
    (S : Finset ι) (j : PosIdx D) : ℝ :=
  ∏ i ∈ S, (D.terms.get j.1).beta i

lemma monoVec_empty {ι : Type*} [Fintype ι] (D : NonnegProductDecomp ι) :
    monoVec D ∅ = fun _ => (1 : ℝ) := by
  funext j
  simp [monoVec]

lemma monoVec_mul_of_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : NonnegProductDecomp ι) {S T : Finset ι} (hST : Disjoint S T) (j : PosIdx D) :
    monoVec D S j * monoVec D T j = monoVec D (S ∪ T) j := by
  unfold monoVec
  rw [← Finset.prod_union hST]

private lemma list_map_sum_eq_fin_sum {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map f).sum = ∑ j : Fin l.length, f (l.get j) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ]
    rw [ih]
    rfl

private lemma sum_fin_eq_sum_posIdx {ι : Type*} [Fintype ι] (D : NonnegProductDecomp ι)
    (g : Fin D.terms.length → ℝ) :
    (∑ j : Fin D.terms.length, (D.terms.get j).eta * g j) =
      ∑ j : PosIdx D, posWeight D j * g j.1 := by
  classical
  let P : Fin D.terms.length → Prop := fun j => 0 < (D.terms.get j).eta
  have h1 : (∑ j : Fin D.terms.length, (D.terms.get j).eta * g j) =
      ∑ j ∈ Finset.univ.filter P, (D.terms.get j).eta * g j := by
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hp
    · rfl
    · have h0 : (D.terms.get j).eta = 0 :=
        le_antisymm (not_lt.mp hp) (D.terms.get j).eta_nonneg
      rw [h0, zero_mul]
  rw [h1]
  let e : PosIdx D ≃ ↥(Finset.univ.filter P) :=
    ⟨fun j => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩,
     fun j => ⟨j.1, (Finset.mem_filter.mp j.2).2⟩,
     fun j => rfl, fun j => rfl⟩
  symm
  calc
    ∑ j : PosIdx D, posWeight D j * g j.1
      = ∑ j : ↥(Finset.univ.filter P), (D.terms.get j.1).eta * g j.1 :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ j ∈ Finset.univ.filter P, (D.terms.get j).eta * g j :=
        Finset.sum_coe_sort (Finset.univ.filter P) (fun j => (D.terms.get j).eta * g j)

lemma wDot_one_monoVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : NonnegProductDecomp ι) (S : Finset ι) :
    wDot (posWeight D) (fun _ => (1 : ℝ)) (monoVec D S) = fourierCoeff D.eval S := by
  unfold wDot monoVec
  simp only [mul_one]
  rw [← sum_fin_eq_sum_posIdx D (fun j => ∏ i ∈ S, (D.terms.get j).beta i)]
  rw [fourierCoeff_decomp, list_map_sum_eq_fin_sum]

lemma wDot_monoVec_of_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : NonnegProductDecomp ι) {S T : Finset ι} (hST : Disjoint S T) :
    wDot (posWeight D) (monoVec D S) (monoVec D T) = fourierCoeff D.eval (S ∪ T) := by
  rw [← wDot_one_monoVec D (S ∪ T)]
  unfold wDot
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_one, mul_assoc, monoVec_mul_of_disjoint D hST j]

lemma wDot_monoVec_compl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : NonnegProductDecomp ι) (S : Finset ι) :
    wDot (posWeight D) (monoVec D S) (monoVec D Sᶜ) = fourierCoeff D.eval Finset.univ := by
  rw [wDot_monoVec_of_disjoint D disjoint_compl_right, Finset.union_compl]

/-- Subspace `V(A)` spanned by monomial vectors `{monoVec D S | S ⊆ A, S.Nonempty}`. -/
noncomputable def subspaceV {s : ℕ} (D : NonnegProductDecomp (Fin s))
    (A : Finset (Fin s)) : Submodule ℝ (PosIdx D → ℝ) :=
  Submodule.span ℝ {f : PosIdx D → ℝ | ∃ S : Finset (Fin s), S ⊆ A ∧ S.Nonempty ∧ f = monoVec D S}

lemma monoVec_mem_subspaceV {s : ℕ} (D : NonnegProductDecomp (Fin s))
    {S A : Finset (Fin s)} (hSA : S ⊆ A) (hSne : S.Nonempty) :
    monoVec D S ∈ subspaceV D A :=
  Submodule.subset_span ⟨S, hSA, hSne, rfl⟩

lemma subspaceV_mono {s : ℕ} (D : NonnegProductDecomp (Fin s))
    {A B : Finset (Fin s)} (hAB : A ⊆ B) :
    subspaceV D A ≤ subspaceV D B := by
  refine Submodule.span_mono ?_
  rintro f ⟨S, hSA, hSne, rfl⟩
  exact ⟨S, hSA.trans hAB, hSne, rfl⟩

lemma WOrth_one_subspaceV {s : ℕ} (hs : 1 ≤ s) (θ : ℝ) (D : NonnegProductDecomp (Fin s))
    (heval : ∀ z : Fin s → Bool, D.eval z = 1 + θ * chi Finset.univ z)
    {A : Finset (Fin s)} (hA : A.card < s) :
    WOrth (posWeight D) (Submodule.span ℝ {fun _ : PosIdx D => (1 : ℝ)}) (subspaceV D A) := by
  refine WOrth.span_span ?_
  rintro x hx y ⟨S, hSA, hSne, rfl⟩
  rw [Set.mem_singleton_iff] at hx
  subst hx
  rw [wDot_one_monoVec, fourierCoeff_weakParity hs θ D heval S]
  have hS_ne : S ≠ ∅ := hSne.ne_empty
  have hS_nu : S ≠ Finset.univ := by
    intro h
    have hcard : S.card = s := by rw [h, Finset.card_fin]
    have hle : S.card ≤ A.card := Finset.card_le_card hSA
    omega
  simp [hS_ne, hS_nu]

lemma WOrth_subspaceV_of_disjoint {s : ℕ} (hs : 1 ≤ s) (θ : ℝ) (D : NonnegProductDecomp (Fin s))
    (heval : ∀ z : Fin s → Bool, D.eval z = 1 + θ * chi Finset.univ z)
    {A B : Finset (Fin s)} (hAB : Disjoint A B) (hcard : A.card + B.card < s) :
    WOrth (posWeight D) (subspaceV D A) (subspaceV D B) := by
  refine WOrth.span_span ?_
  rintro x ⟨S₁, hS₁A, hS₁ne, rfl⟩ y ⟨S₂, hS₂B, _, rfl⟩
  have hdisj : Disjoint S₁ S₂ := hAB.mono hS₁A hS₂B
  rw [wDot_monoVec_of_disjoint D hdisj, fourierCoeff_weakParity hs θ D heval (S₁ ∪ S₂)]
  have hne : S₁ ∪ S₂ ≠ ∅ := by
    intro h
    obtain ⟨a, ha⟩ := hS₁ne
    have : a ∈ (∅ : Finset (Fin s)) := h ▸ Finset.mem_union_left S₂ ha
    simp at this
  have hnu : S₁ ∪ S₂ ≠ Finset.univ := by
    intro h
    have hc1 : (S₁ ∪ S₂).card = s := by rw [h, Finset.card_fin]
    have hc2 : (S₁ ∪ S₂).card ≤ (A ∪ B).card :=
      Finset.card_le_card (Finset.union_subset_union hS₁A hS₂B)
    rw [Finset.card_union_of_disjoint hAB] at hc2
    omega
  simp [hne, hnu]

private lemma monoVec_ne_zero {s : ℕ} (hs : 1 ≤ s) (θ : ℝ) (hθ : θ ≠ 0)
    (D : NonnegProductDecomp (Fin s))
    (heval : ∀ z : Fin s → Bool, D.eval z = 1 + θ * chi Finset.univ z)
    (S : Finset (Fin s)) : monoVec D S ≠ 0 := by
  intro h0
  have huniv_ne : (Finset.univ : Finset (Fin s)) ≠ ∅ := by
    intro h
    have hmem : (⟨0, hs⟩ : Fin s) ∈ (∅ : Finset (Fin s)) := h ▸ Finset.mem_univ _
    simp at hmem
  have hw : wDot (posWeight D) (monoVec D S) (monoVec D Sᶜ) = θ := by
    rw [wDot_monoVec_compl, fourierCoeff_weakParity hs θ D heval Finset.univ]
    simp [huniv_ne]
  rw [h0, wDot_zero_left] at hw
  exact hθ hw.symm

lemma finrank_subspaceV_lb {s : ℕ} (hs : 1 ≤ s) (θ : ℝ) (hθ : θ ≠ 0)
    (D : NonnegProductDecomp (Fin s))
    (heval : ∀ z : Fin s → Bool, D.eval z = 1 + θ * chi Finset.univ z) :
    ∀ n : ℕ, ∀ A : Finset (Fin s), A.card = n → 1 ≤ A.card → A.card < s →
      2 * A.card - 1 ≤ Module.finrank ℝ (subspaceV D A) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hAn hA1 hAs
    by_cases hA_eq1 : A.card = 1
    · rw [hA_eq1]
      have hSne : A.Nonempty := Finset.card_pos.mp (by omega)
      have hmem : monoVec D A ∈ subspaceV D A := monoVec_mem_subspaceV D Subset.rfl hSne
      have hle_sub : Submodule.span ℝ {monoVec D A} ≤ subspaceV D A :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
      have hne : monoVec D A ≠ 0 := monoVec_ne_zero hs θ hθ D heval A
      have hdim1 : Module.finrank ℝ (Submodule.span ℝ {monoVec D A}) = 1 :=
        finrank_span_singleton hne
      calc
        2 * 1 - 1 = 1 := by norm_num
        _ = Module.finrank ℝ (Submodule.span ℝ {monoVec D A}) := hdim1.symm
        _ ≤ Module.finrank ℝ (subspaceV D A) := Submodule.finrank_mono hle_sub
    · have hA2 : 2 ≤ A.card := by omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      set A' : Finset (Fin s) := A.erase a
      have hA'card : A'.card = A.card - 1 := Finset.card_erase_of_mem ha
      have hA'1 : 1 ≤ A'.card := by omega
      have hA's : A'.card < s := by omega
      have hih : 2 * A'.card - 1 ≤ Module.finrank ℝ (subspaceV D A') :=
        ih A'.card (by omega) A' rfl hA'1 hA's
      have hsa : ({a} : Finset (Fin s)).card < s := by
        rw [Finset.card_singleton]
        omega
      have ha1 : 1 ≤ Module.finrank ℝ (subspaceV D {a}) := by
        have hbase := ih 1 (by omega) {a} (Finset.card_singleton a) (by simp) hsa
        simpa using hbase
      have hdisj : Disjoint A' {a} :=
        Finset.disjoint_singleton_right.mpr (Finset.notMem_erase a A)
      have hsum_lt : A'.card + ({a} : Finset (Fin s)).card < s := by
        rw [Finset.card_singleton]
        omega
      have horth : WOrth (posWeight D) (subspaceV D A') (subspaceV D {a}) :=
        WOrth_subspaceV_of_disjoint hs θ D heval hdisj hsum_lt
      have hdim_sup :
          Module.finrank ℝ ↥(subspaceV D A' ⊔ subspaceV D {a}) =
            Module.finrank ℝ (subspaceV D A') + Module.finrank ℝ (subspaceV D {a}) :=
        horth.finrank_sup (posWeight_pos D)
      have horth_compl :
          WOrth (posWeight D) (subspaceV D A' ⊔ subspaceV D {a})
            (Submodule.span ℝ {monoVec D Aᶜ}) := by
        refine WOrth.sup_left ?_ ?_
        · refine WOrth.span_span ?_
          rintro x ⟨S, hSA', hSne, rfl⟩ y hy
          rw [Set.mem_singleton_iff] at hy
          subst hy
          have hSA : S ⊆ A := hSA'.trans (Finset.erase_subset a A)
          have hdisjS : Disjoint S Aᶜ := disjoint_compl_right.mono_left hSA
          rw [wDot_monoVec_of_disjoint D hdisjS, fourierCoeff_weakParity hs θ D heval (S ∪ Aᶜ)]
          have hne_u : S ∪ Aᶜ ≠ ∅ := by
            intro h
            obtain ⟨x₀, hx₀⟩ := hSne
            have : x₀ ∈ (∅ : Finset (Fin s)) := h ▸ Finset.mem_union_left Aᶜ hx₀
            simp at this
          have ha_not_S : a ∉ S := fun hmem => Finset.notMem_erase a A (hSA' hmem)
          have hnu_u : S ∪ Aᶜ ≠ Finset.univ := by
            intro h
            have ha_mem : a ∈ S ∪ Aᶜ := h.symm ▸ Finset.mem_univ a
            rcases Finset.mem_union.mp ha_mem with h1 | h2
            · exact ha_not_S h1
            · exact (Finset.mem_compl.mp h2) ha
          simp [hne_u, hnu_u]
        · refine WOrth.span_span ?_
          rintro x ⟨S, hSa, hSne, rfl⟩ y hy
          rw [Set.mem_singleton_iff] at hy
          subst hy
          have hSeq : S = {a} := (Finset.subset_singleton_iff.mp hSa).resolve_left hSne.ne_empty
          subst hSeq
          have hSA : ({a} : Finset (Fin s)) ⊆ A := Finset.singleton_subset_iff.mpr ha
          have hdisjS : Disjoint ({a} : Finset (Fin s)) Aᶜ := disjoint_compl_right.mono_left hSA
          rw [wDot_monoVec_of_disjoint D hdisjS,
            fourierCoeff_weakParity hs θ D heval (({a} : Finset (Fin s)) ∪ Aᶜ)]
          have hne_u : ({a} : Finset (Fin s)) ∪ Aᶜ ≠ ∅ := by
            intro h
            have : a ∈ (∅ : Finset (Fin s)) := h ▸ Finset.mem_union_left Aᶜ (Finset.mem_singleton_self a)
            simp at this
          have hexists_b : ∃ b ∈ A, b ≠ a := by
            by_contra hno
            push Not at hno
            have hsub : A ⊆ {a} := fun b hb => Finset.mem_singleton.mpr (hno b hb)
            have hle1 : A.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
            omega
          obtain ⟨b, hbA, hba⟩ := hexists_b
          have hnu_u : ({a} : Finset (Fin s)) ∪ Aᶜ ≠ Finset.univ := by
            intro h
            have hb_mem : b ∈ ({a} : Finset (Fin s)) ∪ Aᶜ := h.symm ▸ Finset.mem_univ b
            rcases Finset.mem_union.mp hb_mem with h1 | h2
            · exact hba (Finset.mem_singleton.mp h1)
            · exact (Finset.mem_compl.mp h2) hbA
          split_ifs <;> first | rfl | contradiction
      have hnot_mem : monoVec D A ∉ subspaceV D A' ⊔ subspaceV D {a} := by
        intro hmem
        have hw0 : wDot (posWeight D) (monoVec D A) (monoVec D Aᶜ) = 0 :=
          horth_compl (monoVec D A) hmem (monoVec D Aᶜ) (Submodule.subset_span rfl)
        have huniv_ne : (Finset.univ : Finset (Fin s)) ≠ ∅ := by
          intro h
          have hmem' : (⟨0, hs⟩ : Fin s) ∈ (∅ : Finset (Fin s)) := h ▸ Finset.mem_univ _
          simp at hmem'
        have hwθ : wDot (posWeight D) (monoVec D A) (monoVec D Aᶜ) = θ := by
          rw [wDot_monoVec_compl, fourierCoeff_weakParity hs θ D heval Finset.univ]
          simp [huniv_ne]
        exact hθ (hwθ.symm.trans hw0)
      have hdim_plus1 :
          Module.finrank ℝ ↥((subspaceV D A' ⊔ subspaceV D {a}) ⊔ Submodule.span ℝ {monoVec D A}) =
            Module.finrank ℝ ↥(subspaceV D A' ⊔ subspaceV D {a}) + 1 :=
        Submodule.finrank_sup_span_singleton hnot_mem
      have hsub_le :
          (subspaceV D A' ⊔ subspaceV D {a}) ⊔ Submodule.span ℝ {monoVec D A} ≤ subspaceV D A := by
        refine sup_le (sup_le (subspaceV_mono D (Finset.erase_subset a A))
          (subspaceV_mono D (Finset.singleton_subset_iff.mpr ha))) ?_
        exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          (monoVec_mem_subspaceV D Subset.rfl (Finset.card_pos.mp (by omega))))
      have hmono := Submodule.finrank_mono hsub_le
      rw [hdim_plus1, hdim_sup] at hmono
      omega

/-- **Theorem B2(1) (`arXiv:2611.01055v1` §5 OP #3b):** Subspace-splitting lower bound
    `2s - 2 ≤ D.terms.length` for all `s ≥ 2` and `θ ≠ 0`. -/
theorem theorem_B2_1_subspace_splitting_lb :
    ∀ (s : ℕ) (θ : ℝ) (D : NonnegProductDecomp (Fin s)),
      2 ≤ s → θ ≠ 0 →
      (∀ z : Fin s → Bool, D.eval z = 1 + θ * chi Finset.univ z) →
      2 * s - 2 ≤ D.terms.length := by
  intro s θ D hs hθ heval
  have hs1 : 1 ≤ s := by omega
  let ones : PosIdx D → ℝ := fun _ => 1
  let U0 : Submodule ℝ (PosIdx D → ℝ) := Submodule.span ℝ {ones}
  have hones_ne : ones ≠ 0 := by
    intro h0
    have hw1 : wDot (posWeight D) ones ones = 1 := by
      change wDot (posWeight D) (fun _ => (1 : ℝ)) (monoVec D ∅) = 1
      rw [wDot_one_monoVec, fourierCoeff_weakParity hs1 θ D heval ∅]
      simp
    rw [h0, wDot_zero_left] at hw1
    norm_num at hw1
  have hU0_dim : Module.finrank ℝ U0 = 1 := finrank_span_singleton hones_ne
  by_cases hs2 : s = 2
  · subst hs2
    let A0 : Finset (Fin 2) := {(0 : Fin 2)}
    have hA0_lt : A0.card < 2 := by simp [A0]
    have hA0_lb : 1 ≤ Module.finrank ℝ (subspaceV D A0) := by
      have h := finrank_subspaceV_lb hs1 θ hθ D heval 1 A0 (by simp [A0]) (by simp [A0]) hA0_lt
      simpa [A0] using h
    have horth0 : WOrth (posWeight D) U0 (subspaceV D A0) :=
      WOrth_one_subspaceV hs1 θ D heval hA0_lt
    have hsup_dim := horth0.finrank_sup (posWeight_pos D)
    change Module.finrank ℝ ↥(U0 ⊔ subspaceV D A0) =
        Module.finrank ℝ U0 + Module.finrank ℝ (subspaceV D A0) at hsup_dim
    rw [hU0_dim] at hsup_dim
    have hle : Module.finrank ℝ ↥(U0 ⊔ subspaceV D A0) ≤ Module.finrank ℝ (PosIdx D → ℝ) :=
      Submodule.finrank_le _
    rw [Module.finrank_fintype_fun_eq_card] at hle
    have hcard_le := card_posIdx_le D
    omega
  · have hs3 : 3 ≤ s := by omega
    set m : ℕ := (s - 1) / 2
    have hm1 : 1 ≤ m := by omega
    have hm_le : m ≤ s - 2 := by omega
    let f1 : Fin m ↪ Fin s := ⟨fun i => ⟨i.val, by omega⟩, fun i j h => by
      ext
      simpa using congrArg Fin.val h⟩
    let f2 : Fin (s - 1 - m) ↪ Fin s := ⟨fun i => ⟨m + i.val, by omega⟩, fun i j h => by
      ext
      have := congrArg Fin.val h
      dsimp only at this
      omega⟩
    let A1 : Finset (Fin s) := Finset.univ.map f1
    let A2 : Finset (Fin s) := Finset.univ.map f2
    let A3 : Finset (Fin s) := {⟨s - 1, by omega⟩}
    have hA1_card : A1.card = m := by simp [A1]
    have hA2_card : A2.card = s - 1 - m := by simp [A2]
    have hA3_card : A3.card = 1 := by simp [A3]
    have h12_disj : Disjoint A1 A2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨i, _, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨j, _, hj⟩
      have hi := i.isLt
      have hval : m + j.val = i.val := congrArg Fin.val hj
      omega
    have h13_disj : Disjoint A1 A3 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx3
      rcases Finset.mem_map.mp hx1 with ⟨i, _, rfl⟩
      rw [Finset.mem_singleton] at hx3
      have hi := i.isLt
      have hval : i.val = s - 1 := congrArg Fin.val hx3
      omega
    have h23_disj : Disjoint A2 A3 := by
      rw [Finset.disjoint_left]
      intro x hx2 hx3
      rcases Finset.mem_map.mp hx2 with ⟨i, _, rfl⟩
      rw [Finset.mem_singleton] at hx3
      have hi := i.isLt
      have hval : m + i.val = s - 1 := congrArg Fin.val hx3
      omega
    have hA1_lt : A1.card < s := by omega
    have hA2_lt : A2.card < s := by omega
    have hA3_lt : A3.card < s := by omega
    have h12_lt : A1.card + A2.card < s := by omega
    have h13_lt : A1.card + A3.card < s := by omega
    have h23_lt : A2.card + A3.card < s := by omega
    have hd1 : 2 * m - 1 ≤ Module.finrank ℝ (subspaceV D A1) := by
      simpa [hA1_card] using finrank_subspaceV_lb hs1 θ hθ D heval m A1 hA1_card (by omega) hA1_lt
    have hd2 : 2 * (s - 1 - m) - 1 ≤ Module.finrank ℝ (subspaceV D A2) := by
      simpa [hA2_card] using
        finrank_subspaceV_lb hs1 θ hθ D heval (s - 1 - m) A2 hA2_card (by omega) hA2_lt
    have hd3 : 1 ≤ Module.finrank ℝ (subspaceV D A3) := by
      simpa [hA3_card] using finrank_subspaceV_lb hs1 θ hθ D heval 1 A3 hA3_card (by omega) hA3_lt
    have htot := finrank_sup4_le_card (posWeight_pos D)
      (WOrth_one_subspaceV hs1 θ D heval hA1_lt)
      (WOrth_one_subspaceV hs1 θ D heval hA2_lt)
      (WOrth_one_subspaceV hs1 θ D heval hA3_lt)
      (WOrth_subspaceV_of_disjoint hs1 θ D heval h12_disj h12_lt)
      (WOrth_subspaceV_of_disjoint hs1 θ D heval h13_disj h13_lt)
      (WOrth_subspaceV_of_disjoint hs1 θ D heval h23_disj h23_lt)
    change Module.finrank ℝ U0 + Module.finrank ℝ (subspaceV D A1) +
        Module.finrank ℝ (subspaceV D A2) + Module.finrank ℝ (subspaceV D A3) ≤
        Fintype.card (PosIdx D) at htot
    rw [hU0_dim] at htot
    have hcard_le := card_posIdx_le D
    have hm_sub1 : 1 ≤ s - 1 - m := by omega
    omega

end SubspaceSplitting

/-! ## Section 4: Exact 6-Term Witness at `s = 4` & Theorem B2(2) -/

section Rmin4Exact

private noncomputable def spikeBeta (k i : Fin 4) : ℝ :=
  if i = k then -(2 / 7 : ℝ) else (1 / 7 : ℝ)

private lemma abs_spikeBeta_le_one (k i : Fin 4) : |spikeBeta k i| ≤ 1 := by
  unfold spikeBeta
  split_ifs <;> norm_num

private noncomputable def spikeTerm (k : Fin 4) : NonnegProductTerm (Fin 4) where
  eta := (7 / 36 : ℝ)
  eta_nonneg := by norm_num
  beta := spikeBeta k
  beta_bound := abs_spikeBeta_le_one k

private noncomputable def negTerm : NonnegProductTerm (Fin 4) where
  eta := (7 / 32 : ℝ)
  eta_nonneg := by norm_num
  beta := fun _ => -(1 / 7 : ℝ)
  beta_bound := fun _ => by norm_num

private noncomputable def posTerm : NonnegProductTerm (Fin 4) where
  eta := (1 / 288 : ℝ)
  eta_nonneg := by norm_num
  beta := fun _ => (1 : ℝ)
  beta_bound := fun _ => by norm_num

/-- Explicit 6-term nonnegative product decomposition on `Fin 4` achieving
    `1 + (1 / 343) * chi Finset.univ z`. -/
noncomputable def rmin4Witness : NonnegProductDecomp (Fin 4) where
  terms := [spikeTerm 0, spikeTerm 1, spikeTerm 2, spikeTerm 3, negTerm, posTerm]

lemma rmin4Witness_length : rmin4Witness.terms.length = 6 := rfl

lemma rmin4Witness_eval :
    ∀ z : Fin 4 → Bool, rmin4Witness.eval z = 1 + (1 / 343 : ℝ) * chi Finset.univ z := by
  intro z
  unfold rmin4Witness NonnegProductDecomp.eval NonnegProductTerm.eval chi
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Fin.prod_univ_four]
  dsimp only [spikeTerm, negTerm, posTerm, spikeBeta]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

/-- **Theorem B2(2) (`arXiv:2611.01055v1` §5 OP #3b):** Exact rank `R_min(4, 1/343) = 6`. -/
theorem theorem_B2_2_rmin_4_exact :
    (∃ D : NonnegProductDecomp (Fin 4),
      D.terms.length = 6 ∧
      ∀ z : Fin 4 → Bool, D.eval z = 1 + (1 / 343 : ℝ) * chi Finset.univ z) ∧
    (∀ (θ : ℝ) (D : NonnegProductDecomp (Fin 4)),
      θ ≠ 0 →
      (∀ z : Fin 4 → Bool, D.eval z = 1 + θ * chi Finset.univ z) →
      6 ≤ D.terms.length) :=
  ⟨⟨rmin4Witness, rmin4Witness_length, rmin4Witness_eval⟩,
   fun θ D hθ heval => theorem_B2_1_subspace_splitting_lb 4 θ D (by norm_num) hθ heval⟩

end Rmin4Exact

/-! ## Section 5: Symmetric 1-Spike Hermite Barrier & Theorem B2(3) -/

section Symmetric1SpikeBarrier

open Polynomial

/-- Symmetric 1-spike nonnegative product decomposition (`arXiv:2611.01055v1` §5 OP #3b):
    `L` coordinate-symmetric 1-spike orbits of size `s` (weights `w t > 0`, spike `b t`,
    background `c t`) and `M` diagonal terms (weights `u m > 0`, value `d m`). -/
structure Sym1SpikeDecomp (s L M : ℕ) where
  w : Fin L → ℝ
  hw : ∀ t, 0 < w t
  b : Fin L → ℝ
  c : Fin L → ℝ
  hb : ∀ t, |b t| ≤ 1
  hc : ∀ t, |c t| ≤ 1
  u : Fin M → ℝ
  hu : ∀ m, 0 < u m
  d : Fin M → ℝ
  hd : ∀ m, |d m| ≤ 1

/-- Single orbit term in `Sym1SpikeDecomp`: coordinate `i` receives `b t`, others receive `c t`. -/
noncomputable def Sym1SpikeDecomp.orbitTerm {s L M : ℕ} (D : Sym1SpikeDecomp s L M)
    (t : Fin L) (i : Fin s) : NonnegProductTerm (Fin s) where
  eta := D.w t
  eta_nonneg := (D.hw t).le
  beta := fun j => if j = i then D.b t else D.c t
  beta_bound := fun j => by
    split_ifs
    · exact D.hb t
    · exact D.hc t

/-- Single diagonal term in `Sym1SpikeDecomp`: all coordinates receive `d m`. -/
noncomputable def Sym1SpikeDecomp.diagTerm {s L M : ℕ} (D : Sym1SpikeDecomp s L M)
    (m : Fin M) : NonnegProductTerm (Fin s) where
  eta := D.u m
  eta_nonneg := (D.hu m).le
  beta := fun _ => D.d m
  beta_bound := fun _ => D.hd m

/-- Expansion of a symmetric 1-spike decomposition into a flat `NonnegProductDecomp (Fin s)`. -/
noncomputable def Sym1SpikeDecomp.toDecomp {s L M : ℕ} (D : Sym1SpikeDecomp s L M) :
    NonnegProductDecomp (Fin s) where
  terms :=
    (List.finRange L).flatMap (fun t => (List.finRange s).map (D.orbitTerm t)) ++
      (List.finRange M).map D.diagTerm

private lemma list_length_flatMap_const {α β : Type*} (l : List α) (g : α → List β) (k : ℕ)
    (hg : ∀ x, (g x).length = k) :
    (l.flatMap g).length = l.length * k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, hg x, ih]
    ring

theorem Sym1SpikeDecomp.toDecomp_length {s L M : ℕ} (D : Sym1SpikeDecomp s L M) :
    D.toDecomp.terms.length = L * s + M := by
  unfold Sym1SpikeDecomp.toDecomp
  simp only [List.length_append, List.length_map, List.length_finRange]
  rw [list_length_flatMap_const (List.finRange L) _ s (fun _ => by simp)]
  simp

private lemma list_map_sum_flatMap {α β : Type*} (l : List α) (g : α → List β) (f : β → ℝ) :
    ((l.flatMap g).map f).sum = (l.map (fun x => ((g x).map f).sum)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]

lemma Sym1SpikeDecomp.eval_eq {s L M : ℕ} (D : Sym1SpikeDecomp s L M) (z : Fin s → Bool) :
    D.toDecomp.eval z =
      (∑ t : Fin L, ∑ i : Fin s, (D.orbitTerm t i).eval z) +
        (∑ m : Fin M, (D.diagTerm m).eval z) := by
  unfold NonnegProductDecomp.eval Sym1SpikeDecomp.toDecomp
  simp only [List.map_append, List.sum_append]
  rw [list_map_sum_flatMap]
  simp only [List.map_map, Function.comp_def, ← Fin.sum_univ_def]

/-- Linear moment functional `L_poly θ s P = P.coeff 0 + θ * P.coeff s`. -/
noncomputable def L_poly (θ : ℝ) (s : ℕ) (P : Polynomial ℝ) : ℝ :=
  P.coeff 0 + θ * P.coeff s

/-- Hermite moment operator associated with a symmetric 1-spike decomposition `D`. -/
noncomputable def hermiteMomentSum {s L M : ℕ} (D : Sym1SpikeDecomp s L M) (P : Polynomial ℝ) : ℝ :=
  (∑ m : Fin M, D.u m * P.eval (D.d m)) +
    ∑ t : Fin L, D.w t * ((s : ℝ) * P.eval (D.c t) +
      (D.b t - D.c t) * (Polynomial.derivative P).eval (D.c t))

private lemma prefixSet_eq_map {s k : ℕ} (hk : k ≤ s) :
    Finset.univ.filter (fun j : Fin s => j.val < k) =
      (Finset.univ : Finset (Fin k)).map
        ⟨fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩, fun a b h => by
          ext
          simpa using congrArg Fin.val h⟩ := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · intro hj
    exact ⟨⟨j.val, hj⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact i.isLt

private lemma prefixSet_card {s k : ℕ} (hk : k ≤ s) :
    (Finset.univ.filter (fun j : Fin s => j.val < k)).card = k := by
  rw [prefixSet_eq_map hk, Finset.card_map, Finset.card_fin]

private lemma orbit_prod_sum_eq {s : ℕ} (α : Finset (Fin s)) (b c : ℝ) :
    ∑ i : Fin s, ∏ j ∈ α, (if j = i then b else c) =
      (s : ℝ) * c ^ α.card + (b - c) * ((α.card : ℝ) * c ^ (α.card - 1)) := by
  by_cases hα : α = ∅
  · subst hα
    simp
  · have hpos : 1 ≤ α.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hα)
    have hle : α.card ≤ s := by simpa using Finset.card_le_univ α
    rw [← Finset.sum_add_sum_compl α]
    have h1 :
        ∑ i ∈ α, ∏ j ∈ α, (if j = i then b else c) =
          (α.card : ℝ) * (b * c ^ (α.card - 1)) := by
      have hterm : ∀ i ∈ α, ∏ j ∈ α, (if j = i then b else c) = b * c ^ (α.card - 1) := by
        intro i hi
        rw [← Finset.mul_prod_erase α _ hi]
        have hif : (if i = i then b else c) = b := by simp
        have hrest : ∏ j ∈ α.erase i, (if j = i then b else c) = c ^ (α.card - 1) := by
          calc
            ∏ j ∈ α.erase i, (if j = i then b else c)
              = ∏ _j ∈ α.erase i, c := by
                  refine Finset.prod_congr rfl fun j hj => ?_
                  have hne : j ≠ i := Finset.ne_of_mem_erase hj
                  simp [hne]
            _ = c ^ (α.erase i).card := Finset.prod_const c
            _ = c ^ (α.card - 1) := by rw [Finset.card_erase_of_mem hi]
        rw [hif, hrest]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have h2 :
        ∑ i ∈ αᶜ, ∏ j ∈ α, (if j = i then b else c) =
          ((s : ℝ) - (α.card : ℝ)) * c ^ α.card := by
      have hterm : ∀ i ∈ αᶜ, ∏ j ∈ α, (if j = i then b else c) = c ^ α.card := by
        intro i hi
        have hi' : i ∉ α := Finset.mem_compl.mp hi
        calc
          ∏ j ∈ α, (if j = i then b else c)
            = ∏ _j ∈ α, c := by
                refine Finset.prod_congr rfl fun j hj => ?_
                have hne : j ≠ i := fun hji => hi' (hji ▸ hj)
                simp [hne]
          _ = c ^ α.card := Finset.prod_const c
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Finset.card_compl,
        Fintype.card_fin, Nat.cast_sub hle]
    rw [h1, h2]
    have hcpow : c ^ α.card = c * c ^ (α.card - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
    rw [hcpow]
    ring

private lemma L_poly_hermite_eq_X_pow {s L M : ℕ} (hs : 1 ≤ s) (θ : ℝ)
    (D : Sym1SpikeDecomp s L M)
    (heval : ∀ z : Fin s → Bool, D.toDecomp.eval z = 1 + θ * chi Finset.univ z)
    (k : ℕ) (hk : k ≤ s) :
    L_poly θ s (X ^ k) = hermiteMomentSum D (X ^ k) := by
  let α : Finset (Fin s) := Finset.univ.filter (fun j : Fin s => j.val < k)
  have hcard : α.card = k := prefixSet_card hk
  have hfc_lhs : L_poly θ s (X ^ k) = fourierCoeff D.toDecomp.eval α := by
    rw [fourierCoeff_weakParity hs θ D.toDecomp heval α]
    unfold L_poly
    simp only [Polynomial.coeff_X_pow]
    by_cases hk0 : k = 0
    · subst hk0
      have hα0 : α = ∅ := by
        ext j
        simp [α]
      have hs0 : s ≠ 0 := by omega
      simp [hα0, hs0]
    · by_cases hks : k = s
      · have hαu : α = Finset.univ := by
          ext j
          simp [α, hks]
        have huniv_ne : (Finset.univ : Finset (Fin s)) ≠ ∅ := by
          intro h
          have hmem : (⟨0, hs⟩ : Fin s) ∈ (∅ : Finset (Fin s)) := h ▸ Finset.mem_univ _
          simp at hmem
        have h0k : (0 : ℕ) ≠ k := Ne.symm hk0
        have hsk : s = k := hks.symm
        simp [hαu, huniv_ne, h0k, hsk]
      · have hα_ne0 : α ≠ ∅ := by
          intro h
          have hmem : (⟨0, hs⟩ : Fin s) ∈ α := by
            simp only [α, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          rw [h] at hmem
          simp at hmem
        have hα_neu : α ≠ Finset.univ := by
          intro h
          have hmem : (⟨k, by omega⟩ : Fin s) ∈ α := h ▸ Finset.mem_univ _
          simp only [α, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          omega
        have h0k : (0 : ℕ) ≠ k := Ne.symm hk0
        have hsk : s ≠ k := Ne.symm hks
        simp [hα_ne0, hα_neu, h0k, hsk]
  have hfc_rhs : fourierCoeff D.toDecomp.eval α = hermiteMomentSum D (X ^ k) := by
    rw [fourierCoeff_decomp]
    unfold Sym1SpikeDecomp.toDecomp
    dsimp only
    rw [List.map_append, List.sum_append, list_map_sum_flatMap]
    simp only [List.map_map, Function.comp_def, ← Fin.sum_univ_def]
    have hdiag :
        ∑ m : Fin M, (D.diagTerm m).eta * ∏ j ∈ α, (D.diagTerm m).beta j =
          ∑ m : Fin M, D.u m * (X ^ k).eval (D.d m) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [Sym1SpikeDecomp.diagTerm, Finset.prod_const, hcard]
    have horbit :
        ∑ t : Fin L, ∑ i : Fin s, (D.orbitTerm t i).eta * ∏ j ∈ α, (D.orbitTerm t i).beta j =
          ∑ t : Fin L, D.w t * ((s : ℝ) * (X ^ k).eval (D.c t) +
            (D.b t - D.c t) * (Polynomial.derivative (X ^ k)).eval (D.c t)) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      simp_rw [Sym1SpikeDecomp.orbitTerm, ← Finset.mul_sum]
      congr 1
      rw [orbit_prod_sum_eq α (D.b t) (D.c t), hcard]
      simp [Polynomial.derivative_X_pow]
    rw [horbit, hdiag]
    unfold hermiteMomentSum
    rw [add_comm]
  exact hfc_lhs.trans hfc_rhs

private lemma L_poly_add (θ : ℝ) (s : ℕ) (P Q : Polynomial ℝ) :
    L_poly θ s (P + Q) = L_poly θ s P + L_poly θ s Q := by
  unfold L_poly
  simp only [Polynomial.coeff_add]
  ring

private lemma L_poly_zero (θ : ℝ) (s : ℕ) : L_poly θ s 0 = 0 := by
  unfold L_poly
  simp

private lemma L_poly_sum {ι : Type*} (θ : ℝ) (s : ℕ) (S : Finset ι) (f : ι → Polynomial ℝ) :
    L_poly θ s (∑ k ∈ S, f k) = ∑ k ∈ S, L_poly θ s (f k) := by
  classical
  induction S using Finset.induction with
  | empty => simp [L_poly_zero]
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, L_poly_add, ih]

private lemma L_poly_C_mul (θ : ℝ) (s : ℕ) (a : ℝ) (P : Polynomial ℝ) :
    L_poly θ s (C a * P) = a * L_poly θ s P := by
  unfold L_poly
  simp only [Polynomial.coeff_C_mul]
  ring

private lemma hermiteMomentSum_add {s L M : ℕ} (D : Sym1SpikeDecomp s L M)
    (P Q : Polynomial ℝ) :
    hermiteMomentSum D (P + Q) = hermiteMomentSum D P + hermiteMomentSum D Q := by
  unfold hermiteMomentSum
  simp only [Polynomial.eval_add, Polynomial.derivative_add, mul_add,
    Finset.sum_add_distrib]
  ring

private lemma hermiteMomentSum_zero {s L M : ℕ} (D : Sym1SpikeDecomp s L M) :
    hermiteMomentSum D 0 = 0 := by
  unfold hermiteMomentSum
  simp

private lemma hermiteMomentSum_sum {ι : Type*} {s L M : ℕ} (D : Sym1SpikeDecomp s L M)
    (S : Finset ι) (f : ι → Polynomial ℝ) :
    hermiteMomentSum D (∑ k ∈ S, f k) = ∑ k ∈ S, hermiteMomentSum D (f k) := by
  classical
  induction S using Finset.induction with
  | empty => simp [hermiteMomentSum_zero]
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hermiteMomentSum_add, ih]

private lemma hermiteMomentSum_C_mul {s L M : ℕ} (D : Sym1SpikeDecomp s L M)
    (a : ℝ) (P : Polynomial ℝ) :
    hermiteMomentSum D (C a * P) = a * hermiteMomentSum D P := by
  unfold hermiteMomentSum
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.derivative_C_mul,
    mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun m _ => by ring
  · refine Finset.sum_congr rfl fun t _ => by ring

/-- Exact Hermite moment identity for symmetric 1-spike decompositions (`arXiv:2611.01055v1` §5 OP #3b). -/
theorem L_poly_hermite_eq {s L M : ℕ} (hs : 1 ≤ s) (θ : ℝ)
    (D : Sym1SpikeDecomp s L M)
    (heval : ∀ z : Fin s → Bool, D.toDecomp.eval z = 1 + θ * chi Finset.univ z)
    (P : Polynomial ℝ) (hdeg : P.natDegree ≤ s) :
    L_poly θ s P =
      (∑ m : Fin M, D.u m * P.eval (D.d m)) +
        ∑ t : Fin L, D.w t * ((s : ℝ) * P.eval (D.c t) +
          (D.b t - D.c t) * (Polynomial.derivative P).eval (D.c t)) := by
  change L_poly θ s P = hermiteMomentSum D P
  have hsum : P = ∑ k ∈ Finset.range (s + 1), C (P.coeff k) * X ^ k :=
    Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hdeg)
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  rw [L_poly_sum, hermiteMomentSum_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [L_poly_C_mul, hermiteMomentSum_C_mul,
    L_poly_hermite_eq_X_pow hs θ D heval k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

private noncomputable def hermiteAnnihilator {s L M : ℕ} (D : Sym1SpikeDecomp s L M) :
    Polynomial ℝ :=
  ∏ t : Fin L, (X - C (D.c t)) ^ 2

private lemma hermiteAnnihilator_monic {s L M : ℕ} (D : Sym1SpikeDecomp s L M) :
    (hermiteAnnihilator D).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun t _ => (Polynomial.monic_X_sub_C (D.c t)).pow 2

private lemma hermiteAnnihilator_natDegree {s L M : ℕ} (D : Sym1SpikeDecomp s L M) :
    (hermiteAnnihilator D).natDegree = 2 * L := by
  have hdeg : ∀ t : Fin L, ((X - C (D.c t)) ^ 2).natDegree = 2 := fun t => by
    rw [(Polynomial.monic_X_sub_C (D.c t)).natDegree_pow 2, Polynomial.natDegree_X_sub_C]
  have hind : ∀ S : Finset (Fin L),
      (∏ t ∈ S, (X - C (D.c t)) ^ 2).Monic ∧
        (∏ t ∈ S, (X - C (D.c t)) ^ 2).natDegree = 2 * S.card := by
    intro S
    induction S using Finset.induction with
    | empty => simp [Polynomial.monic_one]
    | @insert a S' ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have hma : ((X - C (D.c a)) ^ 2).Monic := (Polynomial.monic_X_sub_C (D.c a)).pow 2
      refine ⟨hma.mul ih.1, ?_⟩
      rw [hma.natDegree_mul ih.1, hdeg a, ih.2]
      ring
  simpa [hermiteAnnihilator] using (hind Finset.univ).2

private lemma hermiteAnnihilator_eval {s L M : ℕ} (D : Sym1SpikeDecomp s L M) (x : ℝ) :
    (hermiteAnnihilator D).eval x = ∏ t : Fin L, (x - D.c t) ^ 2 := by
  simp [hermiteAnnihilator, Polynomial.eval_prod]

private lemma hermiteAnnihilator_eval_nonneg {s L M : ℕ} (D : Sym1SpikeDecomp s L M) (x : ℝ) :
    0 ≤ (hermiteAnnihilator D).eval x := by
  rw [hermiteAnnihilator_eval]
  exact Finset.prod_nonneg fun t _ => sq_nonneg _

private lemma hermiteAnnihilator_eval_c {s L M : ℕ} (D : Sym1SpikeDecomp s L M) (t : Fin L) :
    (hermiteAnnihilator D).eval (D.c t) = 0 := by
  rw [hermiteAnnihilator_eval]
  exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp)

private lemma hermiteAnnihilator_derivative_eval_c {s L M : ℕ} (D : Sym1SpikeDecomp s L M)
    (t : Fin L) :
    (Polynomial.derivative (hermiteAnnihilator D)).eval (D.c t) = 0 := by
  let Q : Polynomial ℝ := ∏ j ∈ Finset.univ.erase t, (X - C (D.c j)) ^ 2
  have hsplit : hermiteAnnihilator D = (X - C (D.c t)) ^ 2 * Q :=
    (Finset.mul_prod_erase Finset.univ (fun j => (X - C (D.c j)) ^ 2)
      (Finset.mem_univ t)).symm
  rw [hsplit, sq, Polynomial.derivative_mul, Polynomial.derivative_mul]
  simp

private lemma hermiteMomentSum_mul_annihilator {s L M : ℕ} (D : Sym1SpikeDecomp s L M)
    (A : Polynomial ℝ) :
    hermiteMomentSum D (A * hermiteAnnihilator D) =
      ∑ m : Fin M, D.u m * (A * hermiteAnnihilator D).eval (D.d m) := by
  unfold hermiteMomentSum
  have hzero :
      ∑ t : Fin L, D.w t * ((s : ℝ) * (A * hermiteAnnihilator D).eval (D.c t) +
        (D.b t - D.c t) * (Polynomial.derivative (A * hermiteAnnihilator D)).eval (D.c t)) = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    have hev : (A * hermiteAnnihilator D).eval (D.c t) = 0 := by
      rw [Polynomial.eval_mul, hermiteAnnihilator_eval_c D t, mul_zero]
    have hderiv :
        (Polynomial.derivative (A * hermiteAnnihilator D)).eval (D.c t) = 0 := by
      rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
        hermiteAnnihilator_eval_c D t, hermiteAnnihilator_derivative_eval_c D t]
      ring
    rw [hev, hderiv]
    ring
  rw [hzero, add_zero]

private lemma theta_eq_diag_of_monic_annihilator {s L M : ℕ} (hs : 1 ≤ s) (θ : ℝ)
    (D : Sym1SpikeDecomp s L M)
    (heval : ∀ z : Fin s → Bool, D.toDecomp.eval z = 1 + θ * chi Finset.univ z)
    (A : Polynomial ℝ) (hAm : A.Monic) (hAdeg : A.natDegree + 2 * L = s)
    (hA0 : A.eval 0 = 0) :
    θ = ∑ m : Fin M, D.u m * (A.eval (D.d m) * (hermiteAnnihilator D).eval (D.d m)) := by
  let P := A * hermiteAnnihilator D
  have hPm : P.Monic := hAm.mul (hermiteAnnihilator_monic D)
  have hPdeg : P.natDegree = s := by
    dsimp only [P]
    rw [hAm.natDegree_mul (hermiteAnnihilator_monic D), hermiteAnnihilator_natDegree D, hAdeg]
  have hL : L_poly θ s P = θ := by
    unfold L_poly
    have hc0 : P.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp [P, hA0]
    have hcs : P.coeff s = 1 := by
      rw [← hPdeg, Polynomial.coeff_natDegree, hPm.leadingCoeff]
    rw [hc0, hcs]
    ring
  have heq := L_poly_hermite_eq hs θ D heval P (le_of_eq hPdeg)
  change L_poly θ s P = hermiteMomentSum D P at heq
  rw [hL, hermiteMomentSum_mul_annihilator] at heq
  simpa [P, Polynomial.eval_mul] using heq

/-- **Theorem B2(3) (`arXiv:2611.01055v1` §5 OP #3b):** Symmetric 1-spike Hermite moment barrier.
    Every symmetric 1-spike nonnegative product decomposition of `1 + θ * chi Finset.univ` on
    `s ≥ 3` variables with `θ ≠ 0` satisfies `s - 2 ≤ 2 * L`, the sharp parity-refined bounds
    `s^2 - 2s + 4 ≤ 2(Ls + M)` (even `s`) and `s^2 - s + 2 ≤ 2(Ls + M)` (odd `s`), and the
    uniform bound `s * (s - 2) + 4 ≤ 2 * (L * s + M)`. -/
theorem theorem_B2_3_symmetric_1spike_hermite_barrier :
    ∀ (s L M : ℕ) (θ : ℝ) (D : Sym1SpikeDecomp s L M),
      3 ≤ s → θ ≠ 0 →
      (∀ z : Fin s → Bool, D.toDecomp.eval z = 1 + θ * chi Finset.univ z) →
      s - 2 ≤ 2 * L ∧
      (Even s →
        (2 * L = s - 2 → (∀ t : Fin L, D.c t ≠ 0) ∧ 2 ≤ M) ∧
        s ^ 2 - 2 * s + 4 ≤ 2 * (L * s + M)) ∧
      (Odd s →
        s - 1 ≤ 2 * L ∧
        (2 * L = s - 1 → 1 ≤ M) ∧
        s ^ 2 - s + 2 ≤ 2 * (L * s + M)) ∧
      s * (s - 2) + 4 ≤ 2 * (L * s + M) := by
  intro s L M θ D hs hθ heval
  have hs1 : 1 ≤ s := by omega
  have hL_min : s - 2 ≤ 2 * L := by
    by_contra hnot
    have hlt : 2 * L + 2 < s := by omega
    let P := (X ^ 2 : Polynomial ℝ) * hermiteAnnihilator D
    have hPdeg : P.natDegree = 2 + 2 * L := by
      dsimp only [P]
      rw [(Polynomial.monic_X_pow 2).natDegree_mul (hermiteAnnihilator_monic D),
        Polynomial.natDegree_X_pow, hermiteAnnihilator_natDegree D]
    have hPdeg_lt : P.natDegree < s := by omega
    have hL0 : L_poly θ s P = 0 := by
      unfold L_poly
      have hc0 : P.coeff 0 = 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simp [P]
      have hcs : P.coeff s = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hPdeg_lt
      rw [hc0, hcs]
      ring
    have heq := L_poly_hermite_eq hs1 θ D heval P hPdeg_lt.le
    change L_poly θ s P = hermiteMomentSum D P at heq
    rw [hL0, hermiteMomentSum_mul_annihilator] at heq
    have hsum_zero :
        ∑ m : Fin M, D.u m * (D.d m ^ 2 * (hermiteAnnihilator D).eval (D.d m)) = 0 := by
      simpa [P, Polynomial.eval_mul] using heq.symm
    have hnonneg :
        ∀ m ∈ (Finset.univ : Finset (Fin M)),
          0 ≤ D.u m * (D.d m ^ 2 * (hermiteAnnihilator D).eval (D.d m)) := by
      intro m _
      exact mul_nonneg (D.hu m).le
        (mul_nonneg (sq_nonneg _) (hermiteAnnihilator_eval_nonneg D (D.d m)))
    have hmem_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero
    have hvanish :
        ∀ m : Fin M, D.d m = 0 ∨ (hermiteAnnihilator D).eval (D.d m) = 0 := by
      intro m
      have hm := hmem_zero m (Finset.mem_univ m)
      rcases mul_eq_zero.mp hm with hu0 | hrest
      · exact absurd hu0 (D.hu m).ne'
      · rcases mul_eq_zero.mp hrest with hd0 | hp0
        · exact Or.inl (sq_eq_zero_iff.mp hd0)
        · exact Or.inr hp0
    have hAdeg : (X ^ (s - 2 * L) : Polynomial ℝ).natDegree + 2 * L = s := by
      rw [Polynomial.natDegree_X_pow]
      omega
    have hA0 : (X ^ (s - 2 * L) : Polynomial ℝ).eval 0 = 0 := by
      simp [zero_pow (by omega : s - 2 * L ≠ 0)]
    have hθ_eq := theta_eq_diag_of_monic_annihilator hs1 θ D heval (X ^ (s - 2 * L))
      (Polynomial.monic_X_pow _) hAdeg hA0
    have hrhs0 :
        ∑ m : Fin M, D.u m * ((X ^ (s - 2 * L) : Polynomial ℝ).eval (D.d m) *
          (hermiteAnnihilator D).eval (D.d m)) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      rcases hvanish m with hd0 | hp0
      · simp [hd0, zero_pow (by omega : s - 2 * L ≠ 0)]
      · simp [hp0]
    exact hθ (hθ_eq.trans hrhs0)
  have hEven_branch :
      Even s →
        (2 * L = s - 2 → (∀ t : Fin L, D.c t ≠ 0) ∧ 2 ≤ M) ∧
        s ^ 2 - 2 * s + 4 ≤ 2 * (L * s + M) := by
    intro hsEven
    have hEvenCore : 2 * L = s - 2 → (∀ t : Fin L, D.c t ≠ 0) ∧ 2 ≤ M := by
      intro hL2
      have hdeg_lt : (hermiteAnnihilator D).natDegree < s := by
        rw [hermiteAnnihilator_natDegree D]
        omega
      have heq0 := L_poly_hermite_eq hs1 θ D heval (hermiteAnnihilator D) hdeg_lt.le
      change L_poly θ s (hermiteAnnihilator D) = hermiteMomentSum D (hermiteAnnihilator D) at heq0
      have hL_p0 : L_poly θ s (hermiteAnnihilator D) = (hermiteAnnihilator D).eval 0 := by
        unfold L_poly
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt]
        ring
      have hR_p0 :
          hermiteMomentSum D (hermiteAnnihilator D) =
            ∑ m : Fin M, D.u m * (hermiteAnnihilator D).eval (D.d m) := by
        simpa using hermiteMomentSum_mul_annihilator D 1
      have hmom0 :
          (hermiteAnnihilator D).eval 0 =
            ∑ m : Fin M, D.u m * (hermiteAnnihilator D).eval (D.d m) := by
        rw [← hL_p0, ← hR_p0]
        exact heq0
      have hc_ne : ∀ t : Fin L, D.c t ≠ 0 := by
        intro t hct0
        have hp0_zero : (hermiteAnnihilator D).eval 0 = 0 := by
          rw [hermiteAnnihilator_eval]
          exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [hct0])
        have hsum_zero : ∑ m : Fin M, D.u m * (hermiteAnnihilator D).eval (D.d m) = 0 :=
          hmom0.symm.trans hp0_zero
        have hnonneg :
            ∀ m ∈ (Finset.univ : Finset (Fin M)),
              0 ≤ D.u m * (hermiteAnnihilator D).eval (D.d m) :=
          fun m _ => mul_nonneg (D.hu m).le (hermiteAnnihilator_eval_nonneg D (D.d m))
        have hmem_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero
        have hp0_diag : ∀ m : Fin M, (hermiteAnnihilator D).eval (D.d m) = 0 := by
          intro m
          rcases mul_eq_zero.mp (hmem_zero m (Finset.mem_univ m)) with hu0 | hp0
          · exact absurd hu0 (D.hu m).ne'
          · exact hp0
        have hAdeg : (X ^ 2 : Polynomial ℝ).natDegree + 2 * L = s := by
          rw [Polynomial.natDegree_X_pow]
          omega
        have hθ_eq := theta_eq_diag_of_monic_annihilator hs1 θ D heval (X ^ 2)
          (Polynomial.monic_X_pow 2) hAdeg (by simp)
        have hrhs0 :
            ∑ m : Fin M, D.u m * ((X ^ 2 : Polynomial ℝ).eval (D.d m) *
              (hermiteAnnihilator D).eval (D.d m)) = 0 := by
          refine Finset.sum_eq_zero fun m _ => ?_
          simp [hp0_diag m]
        exact hθ (hθ_eq.trans hrhs0)
      have hM_ne0 : M ≠ 0 := by
        intro hM0
        subst hM0
        have hp0_zero : (hermiteAnnihilator D).eval 0 = 0 := by simpa using hmom0
        rw [hermiteAnnihilator_eval] at hp0_zero
        rcases Finset.prod_eq_zero_iff.mp hp0_zero with ⟨t, _, ht⟩
        have hct0 : D.c t = 0 := by
          have : (0 - D.c t) = 0 := sq_eq_zero_iff.mp ht
          linarith
        exact hc_ne t hct0
      have hM_ne1 : M ≠ 1 := by
        intro hM1
        let m₀ : Fin M := ⟨0, by omega⟩
        let A : Polynomial ℝ := X * (X - C (D.d m₀))
        have hAm : A.Monic := Polynomial.monic_X.mul (Polynomial.monic_X_sub_C (D.d m₀))
        have hAdeg : A.natDegree + 2 * L = s := by
          dsimp only [A]
          rw [Polynomial.monic_X.natDegree_mul (Polynomial.monic_X_sub_C (D.d m₀)),
            Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C]
          omega
        have hA0 : A.eval 0 = 0 := by simp [A]
        have hθ_eq := theta_eq_diag_of_monic_annihilator hs1 θ D heval A hAm hAdeg hA0
        have hrhs0 :
            ∑ m : Fin M, D.u m * (A.eval (D.d m) * (hermiteAnnihilator D).eval (D.d m)) = 0 := by
          refine Finset.sum_eq_zero fun m _ => ?_
          have hm : m = m₀ := Fin.ext (by omega)
          simp [A, hm]
        exact hθ (hθ_eq.trans hrhs0)
      exact ⟨hc_ne, by omega⟩
    refine ⟨hEvenCore, ?_⟩
    rcases hsEven with ⟨r, hr⟩
    have h2s : 2 * s ≤ s ^ 2 := by nlinarith
    by_cases hL2 : 2 * L = s - 2
    · have hM2 : 2 ≤ M := (hEvenCore hL2).2
      zify [h2s, (by omega : 2 ≤ s)] at hL2 hM2 ⊢
      nlinarith
    · have hLs : s ≤ 2 * L := by omega
      zify [h2s] at hLs ⊢
      nlinarith
  have hOdd_branch :
      Odd s →
        s - 1 ≤ 2 * L ∧
        (2 * L = s - 1 → 1 ≤ M) ∧
        s ^ 2 - s + 2 ≤ 2 * (L * s + M) := by
    intro hsOdd
    rcases hsOdd with ⟨r, hr⟩
    have hL_lb : s - 1 ≤ 2 * L := by omega
    have hM_lb : 2 * L = s - 1 → 1 ≤ M := by
      intro hL1
      by_contra hM0
      have hM_eq0 : M = 0 := by omega
      subst hM_eq0
      have hAdeg : (X : Polynomial ℝ).natDegree + 2 * L = s := by
        rw [Polynomial.natDegree_X]
        omega
      have hθ_eq := theta_eq_diag_of_monic_annihilator hs1 θ D heval X
        Polynomial.monic_X hAdeg (by simp)
      have hrhs0 :
          ∑ m : Fin 0, D.u m * ((X : Polynomial ℝ).eval (D.d m) *
            (hermiteAnnihilator D).eval (D.d m)) = 0 := by
        simp
      exact hθ (hθ_eq.trans hrhs0)
    refine ⟨hL_lb, hM_lb, ?_⟩
    have hs2 : s ≤ s ^ 2 := by nlinarith
    by_cases hL1 : 2 * L = s - 1
    · have hM1 : 1 ≤ M := hM_lb hL1
      zify [hs2, hs1] at hL1 hM1 ⊢
      nlinarith
    · have hLs : s + 1 ≤ 2 * L := by omega
      zify [hs2] at hLs ⊢
      nlinarith
  have hUnif : s * (s - 2) + 4 ≤ 2 * (L * s + M) := by
    have h2 : 2 ≤ s := by omega
    rcases Nat.even_or_odd s with hsEven | hsOdd
    · have h := (hEven_branch hsEven).2
      have h2s : 2 * s ≤ s ^ 2 := by nlinarith
      zify [h2, h2s] at h ⊢
      nlinarith
    · have h := (hOdd_branch hsOdd).2.2
      have hs2 : s ≤ s ^ 2 := by nlinarith
      zify [h2, hs2] at h ⊢
      nlinarith
  exact ⟨hL_min, hEven_branch, hOdd_branch, hUnif⟩

end Symmetric1SpikeBarrier

/-! ## Section 6: Tight 11-Term Symmetric 1-Spike Witness at `s = 5` -/

section S5TightWitness

/-- Explicit 11-term symmetric 1-spike decomposition on `Fin 5` (`L = 2`, `M = 1`)
    achieving `1 + (1 / 256) * chi Finset.univ z`, matching `(5^2 - 5 + 2) / 2 = 11`. -/
noncomputable def s5Witness : Sym1SpikeDecomp 5 2 1 where
  w := fun t => if t = 0 then (1 / 9 : ℝ) else (11 / 125 : ℝ)
  hw := fun t => by fin_cases t <;> norm_num
  b := fun t => if t = 0 then -(1 / 2 : ℝ) else (7 / 22 : ℝ)
  c := fun t => if t = 0 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)
  hb := fun t => by fin_cases t <;> norm_num
  hc := fun t => by fin_cases t <;> norm_num
  u := fun _ => (1 / 225 : ℝ)
  hu := fun _ => by norm_num
  d := fun _ => (1 : ℝ)
  hd := fun _ => by norm_num

lemma s5Witness_eval :
    ∀ z : Fin 5 → Bool, s5Witness.toDecomp.eval z = 1 + (1 / 256 : ℝ) * chi Finset.univ z := by
  intro z
  rw [s5Witness.eval_eq z, Fin.sum_univ_two, Fin.sum_univ_one]
  simp only [Fin.sum_univ_five, NonnegProductTerm.eval, Sym1SpikeDecomp.orbitTerm,
    Sym1SpikeDecomp.diagTerm, s5Witness, chi, Fin.prod_univ_five]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

/-- **Tightness Witness (`s = 5`, `L = 2`, `M = 1`, `11` terms):**
    Achieves `1 + (1 / 256) * chi Finset.univ z` with `11 = (5^2 - 5 + 2) / 2` terms,
    matching the odd-`s` Hermite barrier `theorem_B2_3_symmetric_1spike_hermite_barrier`. -/
theorem theorem_B2_3_s5_tight_witness :
    s5Witness.toDecomp.terms.length = 11 ∧
      (∀ z : Fin 5 → Bool, s5Witness.toDecomp.eval z = 1 + (1 / 256 : ℝ) * chi Finset.univ z) ∧
      (∀ (L M : ℕ) (θ : ℝ) (D : Sym1SpikeDecomp 5 L M),
        θ ≠ 0 → (∀ z : Fin 5 → Bool, D.toDecomp.eval z = 1 + θ * chi Finset.univ z) →
        11 ≤ D.toDecomp.terms.length) := by
  refine ⟨by simpa using s5Witness.toDecomp_length, s5Witness_eval, ?_⟩
  intro L M θ D hθ heval
  have hbar := (theorem_B2_3_symmetric_1spike_hermite_barrier 5 L M θ D (by norm_num) hθ heval).2.2.1
    ⟨2, rfl⟩
  rw [D.toDecomp_length]
  omega

end S5TightWitness

end AMCTseitinThreshold
