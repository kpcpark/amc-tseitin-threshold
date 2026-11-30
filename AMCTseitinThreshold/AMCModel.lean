import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# AMCTseitinThreshold.AMCModel: Algebraic Monotone Calculus Model, Finset Fourier & Tseitin Cuts

## Mathematical Context
- **`arXiv:2611.01055v1` / `ECCC TR26-305` (Fedor Part, *Nonnegative Rank Bounds for the Algebraic Monotone Calculus*):**
  - `Def 2.4` ($\Sigma\Pi\Sigma\text{-}\mathsf{AMC}$), `Lemma 2.6`, `Cor 2.9` (automatic set-multilinearity & nonnegative product decomposition $\sum_j \eta'_j \prod_i (1 + \beta_{j,i} z_i)$ with $\eta'_j \ge 0$, $\beta_{j,i} \in [-1, 1]$).
  - `Thm 3.24` (Tseitin exponential lower bound for constant-degree expanders), `Lemma 3.27` (cut-telescoping identity $\sum_i B_{v_i} H_{i-1} = 1$), `Lemma 3.28` (quadratic weak-parity product decomposition), `Thm 3.29`, `Cor 3.30` ($\Sigma\Pi\Sigma\text{-}\mathsf{AMC}$ vs $\Sigma\Pi\Sigma\text{-}\mathsf{AMC}_b$ separation), and `§5 OP #3` (exact $2^{-\Theta(n)}$ Tseitin threshold & weak-parity nonnegative rank).

## Module Scope (`AMCTseitinThreshold`)
1. **Sign & parity helpers:** `pm1`, `strictSign` (strict at `0` so `strictSign 0 = 1` and `strictSign x ^ 2 = 1` unconditionally), and `paritySign : ZMod 2 → ℝ`.
2. **Elementary `Finset` Fourier analysis on `(ι → Bool) → ℝ`:** `chi`, `fourierCoeff`, linearity, orthogonality (`fourierCoeff_chi`), and `prod_one_add_beta` / `fourierCoeff_prod_one_add` (zero `MeasureTheory`/`AddChar`).
3. **Nonnegative product decomposition (`Def 2.4` / `Cor 2.9`):** `NonnegProductTerm`, `NonnegProductDecomp`, closure under `.add` and `.mul`, `modal_domination`, and `canonical_refinement`.
4. **Graph cuts & shifted Tseitin polynomial:** `Edge`, `crosses` (via `Sym2.lift` + `Bool.xor`), `cutEdges`, `vertexViol`, `tseitinShift`, `tseitinShift_nonneg_of_odd`, and `vertexViol_decomp`.
-/

namespace AMCTseitinThreshold

open Finset

/-! ## Section 1: Sign & Parity Helpers -/

section SignParity

/-- Map a Boolean coordinate `b : Bool` to `±1 ∈ ℝ` (`false ↦ 1`, `true ↦ -1`). -/
def pm1 (b : Bool) : ℝ := if b then -1 else 1

@[simp] lemma pm1_false : pm1 false = 1 := rfl
@[simp] lemma pm1_true : pm1 true = -1 := rfl

theorem pm1_sq : ∀ (b : Bool), pm1 b * pm1 b = 1 := by
  intro b
  cases b <;> norm_num [pm1]

theorem abs_pm1 : ∀ (b : Bool), |pm1 b| = 1 := by
  intro b
  cases b <;> norm_num [pm1]

lemma sum_pm1 : (∑ b : Bool, pm1 b) = 0 := by
  norm_num [Fintype.sum_bool, pm1]

/-- Strict sign returning `+1` at `0` so `strictSign x ^ 2 = 1` unconditionally. -/
noncomputable def strictSign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

theorem strictSign_sq : ∀ (x : ℝ), strictSign x ^ 2 = 1 := by
  intro x
  unfold strictSign
  split_ifs <;> norm_num

theorem strictSign_mul_self : ∀ (x : ℝ), strictSign x * strictSign x = 1 := by
  intro x
  unfold strictSign
  split_ifs <;> norm_num

theorem strictSign_abs_mul : ∀ (x : ℝ), |x| * strictSign x = x := by
  intro x
  unfold strictSign
  split_ifs with h
  · rw [abs_of_nonneg h, mul_one]
  · rw [abs_of_neg (not_le.mp h)]; ring

theorem mul_strictSign : ∀ (x : ℝ), x * strictSign x = |x| := by
  intro x
  unfold strictSign
  split_ifs with h
  · rw [abs_of_nonneg h, mul_one]
  · rw [abs_of_neg (not_le.mp h)]; ring

theorem strictSign_pm1 : ∀ (x : ℝ), ∃ b : Bool, pm1 b = strictSign x := by
  intro x
  by_cases h : 0 ≤ x
  · exact ⟨false, by simp [strictSign, h]⟩
  · exact ⟨true, by simp [strictSign, h]⟩

/-- Parity character `(-1)^x` on `ZMod 2`. -/
def paritySign (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

@[simp] lemma paritySign_zero : paritySign 0 = 1 := by
  simp [paritySign]

@[simp] lemma paritySign_one : paritySign 1 = -1 := by
  simp [paritySign]

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem paritySign_add : ∀ (x y : ZMod 2), paritySign (x + y) = paritySign x * paritySign y := by
  intro x y
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;>
    simp [paritySign, h11, h10]

theorem paritySign_sq : ∀ (x : ZMod 2), paritySign x ^ 2 = 1 := by
  intro x
  fin_cases x <;> norm_num [paritySign]

theorem paritySign_sum :
    ∀ {α : Type*} (S : Finset α) (c : α → ZMod 2),
      paritySign (∑ i ∈ S, c i) = ∏ i ∈ S, paritySign (c i) := by
  intro α S c
  classical
  induction S using Finset.induction with
  | empty => simp [paritySign_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, paritySign_add, ih]

end SignParity

/-! ## Section 2: Elementary `Finset` Fourier Analysis on `(ι → Bool) → ℝ` -/

section Fourier

/-- Walsh character `χ_α(z) = ∏_{i ∈ α} pm1 (z i)`. -/
def chi {ι : Type*} [DecidableEq ι] (α : Finset ι) (z : ι → Bool) : ℝ :=
  ∏ i ∈ α, pm1 (z i)

@[simp] theorem chi_empty {ι : Type*} [DecidableEq ι] :
    ∀ (z : ι → Bool), chi (∅ : Finset ι) z = 1 := by
  intro z
  simp [chi]

theorem chi_mul {ι : Type*} [DecidableEq ι] :
    ∀ (α β : Finset ι) (z : ι → Bool), chi α z * chi β z = chi (symmDiff α β) z := by
  intro α β z
  unfold chi
  have hαs : α \ (α ∩ β) = α \ β := by ext; simp
  have hβs : β \ (α ∩ β) = β \ α := by ext; simp
  have hα : ∏ i ∈ α, pm1 (z i) = (∏ i ∈ α \ β, pm1 (z i)) * ∏ i ∈ α ∩ β, pm1 (z i) := by
    rw [← Finset.prod_sdiff (Finset.inter_subset_left : α ∩ β ⊆ α), hαs, mul_comm]
  have hβ : ∏ i ∈ β, pm1 (z i) = (∏ i ∈ β \ α, pm1 (z i)) * ∏ i ∈ α ∩ β, pm1 (z i) := by
    rw [← Finset.prod_sdiff (Finset.inter_subset_right : α ∩ β ⊆ β), hβs, mul_comm]
  rw [hα, hβ]
  calc
    ((∏ i ∈ α \ β, pm1 (z i)) * ∏ i ∈ α ∩ β, pm1 (z i)) *
        ((∏ i ∈ β \ α, pm1 (z i)) * ∏ i ∈ α ∩ β, pm1 (z i))
      = ((∏ i ∈ α \ β, pm1 (z i)) * ∏ i ∈ β \ α, pm1 (z i)) *
          ((∏ i ∈ α ∩ β, pm1 (z i)) * ∏ i ∈ α ∩ β, pm1 (z i)) := by ring
    _ = (∏ i ∈ (α \ β) ∪ (β \ α), pm1 (z i)) * ∏ i ∈ α ∩ β, (pm1 (z i) * pm1 (z i)) := by
          rw [Finset.prod_union disjoint_sdiff_sdiff, Finset.prod_mul_distrib]
    _ = ∏ i ∈ symmDiff α β, pm1 (z i) := by
          have h1 : (∏ i ∈ α ∩ β, pm1 (z i) * pm1 (z i)) = 1 := by
            apply Finset.prod_eq_one
            intro i _
            exact pm1_sq (z i)
          rw [h1, mul_one, symmDiff_def]

theorem chi_sq {ι : Type*} [DecidableEq ι] :
    ∀ (α : Finset ι) (z : ι → Bool), chi α z * chi α z = 1 := by
  intro α z
  rw [chi_mul, symmDiff_self]
  exact chi_empty z

theorem sum_chi_eq {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (α : Finset ι), ∑ z : ι → Bool, chi α z = if α = ∅ then (2 : ℝ) ^ Fintype.card ι else 0 := by
  intro α
  have hprod :
      (∏ i : ι, ∑ b : Bool, (if i ∈ α then pm1 b else (1 : ℝ))) = ∑ z : ι → Bool, chi α z := by
    rw [Fintype.prod_sum (fun i b => if i ∈ α then pm1 b else (1 : ℝ))]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold chi
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [← hprod]
  split_ifs with hα
  · subst hα
    simp
  · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hα
    apply Finset.prod_eq_zero (Finset.mem_univ i₀)
    simp [hi₀]

/-- Normalized Fourier coefficient `ĝ(α) = 2^{-|ι|} ∑_{z ∈ {0,1}^ι} g(z) χ_α(z)`. -/
noncomputable def fourierCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) (α : Finset ι) : ℝ :=
  (1 / (2 : ℝ) ^ Fintype.card ι) * ∑ z : ι → Bool, g z * chi α z

theorem fourierCoeff_add {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (g₁ g₂ : (ι → Bool) → ℝ) (α : Finset ι),
      fourierCoeff (fun z => g₁ z + g₂ z) α = fourierCoeff g₁ α + fourierCoeff g₂ α := by
  intro g₁ g₂ α
  simp only [fourierCoeff, add_mul, Finset.sum_add_distrib, mul_add]

theorem fourierCoeff_sub {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (g₁ g₂ : (ι → Bool) → ℝ) (α : Finset ι),
      fourierCoeff (fun z => g₁ z - g₂ z) α = fourierCoeff g₁ α - fourierCoeff g₂ α := by
  intro g₁ g₂ α
  simp only [fourierCoeff, sub_mul, Finset.sum_sub_distrib, mul_sub]

theorem fourierCoeff_smul {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (c : ℝ) (g : (ι → Bool) → ℝ) (α : Finset ι),
      fourierCoeff (fun z => c * g z) α = c * fourierCoeff g α := by
  intro c g α
  simp only [fourierCoeff, mul_assoc, ← Finset.mul_sum]
  ring

theorem fourierCoeff_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (s : Finset κ) (f : κ → (ι → Bool) → ℝ) (α : Finset ι),
      fourierCoeff (fun z => ∑ k ∈ s, f k z) α = ∑ k ∈ s, fourierCoeff (f k) α := by
  intro s f α
  simp only [fourierCoeff, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem fourierCoeff_const {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (c : ℝ) (α : Finset ι), fourierCoeff (fun _ => c) α = if α = ∅ then c else 0 := by
  intro c α
  have hpow : (2 : ℝ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ two_ne_zero
  unfold fourierCoeff
  rw [← Finset.mul_sum, sum_chi_eq]
  split_ifs
  · field_simp [hpow]
  · simp

theorem fourierCoeff_chi {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (α β : Finset ι), fourierCoeff (chi β) α = if α = β then 1 else 0 := by
  intro α β
  have hpow : (2 : ℝ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ two_ne_zero
  unfold fourierCoeff
  simp_rw [chi_mul]
  have hbot : symmDiff β α = ∅ ↔ α = β := by
    rw [← Finset.bot_eq_empty, symmDiff_eq_bot, eq_comm]
  simp only [sum_chi_eq, hbot]
  split_ifs
  · field_simp [hpow]
  · simp

theorem prod_one_add_beta {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (β : ι → ℝ) (z : ι → Bool),
      ∏ i : ι, (1 + β i * pm1 (z i)) = ∑ S : Finset ι, (∏ i ∈ S, β i) * chi S z := by
  intro β z
  have h : ∏ i : ι, (β i * pm1 (z i) + 1) =
      ∑ S : Finset ι, (∏ i ∈ S, β i * pm1 (z i)) * ∏ _i ∈ Sᶜ, (1 : ℝ) :=
    Fintype.prod_add (fun i => β i * pm1 (z i)) (fun _ => (1 : ℝ))
  simp_rw [add_comm (1 : ℝ)]
  rw [h]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib]
  rfl

theorem fourierCoeff_prod_one_add {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (β : ι → ℝ) (α : Finset ι),
      fourierCoeff (fun z => ∏ i : ι, (1 + β i * pm1 (z i))) α = ∏ i ∈ α, β i := by
  intro β α
  simp_rw [prod_one_add_beta]
  rw [fourierCoeff_sum]
  simp_rw [fourierCoeff_smul, fourierCoeff_chi]
  simp

end Fourier

/-! ## Section 3: Nonnegative Product Decomposition Model (`Def 2.4` / `Cor 2.9`) -/

section NonnegProduct

/-- A single nonnegative product term `η * ∏_i (1 + β_i z_i)` with `η ≥ 0` and `|β_i| ≤ 1`. -/
structure NonnegProductTerm (ι : Type*) [Fintype ι] where
  eta : ℝ
  eta_nonneg : 0 ≤ eta
  beta : ι → ℝ
  beta_bound : ∀ i, |beta i| ≤ 1

/-- Evaluate a `NonnegProductTerm` at `z : ι → Bool`. -/
noncomputable def NonnegProductTerm.eval {ι : Type*} [Fintype ι]
    (t : NonnegProductTerm ι) (z : ι → Bool) : ℝ :=
  t.eta * ∏ i : ι, (1 + t.beta i * pm1 (z i))

theorem NonnegProductTerm.eval_nonneg {ι : Type*} [Fintype ι] :
    ∀ (t : NonnegProductTerm ι) (z : ι → Bool), 0 ≤ t.eval z := by
  intro t z
  refine mul_nonneg t.eta_nonneg (Finset.prod_nonneg fun i _ => ?_)
  have h1 : |t.beta i * pm1 (z i)| ≤ 1 := by
    rw [abs_mul, abs_pm1, mul_one]
    exact t.beta_bound i
  linarith [(abs_le.mp h1).1]

/-- A finite sum (represented as a `List`) of nonnegative product terms. -/
structure NonnegProductDecomp (ι : Type*) [Fintype ι] where
  terms : List (NonnegProductTerm ι)

/-- Evaluate a `NonnegProductDecomp` at `z : ι → Bool`. -/
noncomputable def NonnegProductDecomp.eval {ι : Type*} [Fintype ι]
    (D : NonnegProductDecomp ι) (z : ι → Bool) : ℝ :=
  (D.terms.map (fun t => t.eval z)).sum

theorem NonnegProductDecomp.eval_nonneg {ι : Type*} [Fintype ι] :
    ∀ (D : NonnegProductDecomp ι) (z : ι → Bool), 0 ≤ D.eval z := by
  intro D z
  apply List.sum_nonneg
  intro x hx
  rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
  exact t.eval_nonneg z

private lemma one_add_mul_nonneg_of_abs_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    0 ≤ 1 + a * b := by
  have hab : |a * b| ≤ 1 := by
    rw [abs_mul]
    calc
      |a| * |b| ≤ 1 * |b| := mul_le_mul_of_nonneg_right ha (abs_nonneg b)
      _ = |b| := one_mul _
      _ ≤ 1 := hb
  linarith [(abs_le.mp hab).1]

private lemma abs_add_le_one_add_mul_of_abs_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a + b| ≤ 1 + a * b := by
  have ha2 : a ^ 2 ≤ 1 := by nlinarith [sq_abs a, abs_nonneg a]
  have hb2 : b ^ 2 ≤ 1 := by nlinarith [sq_abs b, abs_nonneg b]
  have h0 : 0 ≤ 1 + a * b := one_add_mul_nonneg_of_abs_le_one ha hb
  have hsq : (a + b) ^ 2 ≤ (1 + a * b) ^ 2 := by nlinarith
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Pointwise product of two `NonnegProductTerm`s using `(1 + a z)(1 + b z) = (1 + ab) + (a + b)z`. -/
noncomputable def NonnegProductTerm.mul {ι : Type*} [Fintype ι]
    (t₁ t₂ : NonnegProductTerm ι) : NonnegProductTerm ι where
  eta := t₁.eta * t₂.eta * ∏ i : ι, (1 + t₁.beta i * t₂.beta i)
  eta_nonneg := by
    refine mul_nonneg (mul_nonneg t₁.eta_nonneg t₂.eta_nonneg) (Finset.prod_nonneg fun i _ => ?_)
    exact one_add_mul_nonneg_of_abs_le_one (t₁.beta_bound i) (t₂.beta_bound i)
  beta := fun i =>
    if 1 + t₁.beta i * t₂.beta i = 0 then 0
    else (t₁.beta i + t₂.beta i) / (1 + t₁.beta i * t₂.beta i)
  beta_bound := fun i => by
    split_ifs with h0
    · norm_num
    · have hpos : 0 < 1 + t₁.beta i * t₂.beta i :=
        lt_of_le_of_ne (one_add_mul_nonneg_of_abs_le_one (t₁.beta_bound i) (t₂.beta_bound i))
          (Ne.symm h0)
      rw [abs_div, abs_of_pos hpos, div_le_one hpos]
      exact abs_add_le_one_add_mul_of_abs_le_one (t₁.beta_bound i) (t₂.beta_bound i)

theorem NonnegProductTerm.mul_eval {ι : Type*} [Fintype ι] :
    ∀ (t₁ t₂ : NonnegProductTerm ι) (z : ι → Bool), (t₁.mul t₂).eval z = t₁.eval z * t₂.eval z := by
  intro t₁ t₂ z
  unfold NonnegProductTerm.mul NonnegProductTerm.eval
  dsimp only
  have hpair : ∀ i : ι,
      (1 + t₁.beta i * pm1 (z i)) * (1 + t₂.beta i * pm1 (z i)) =
        (1 + t₁.beta i * t₂.beta i) + (t₁.beta i + t₂.beta i) * pm1 (z i) := fun i => by
    have hsq : pm1 (z i) * pm1 (z i) = 1 := pm1_sq (z i)
    linear_combination (t₁.beta i * t₂.beta i) * hsq
  have hrhs :
      (t₁.eta * ∏ i : ι, (1 + t₁.beta i * pm1 (z i))) *
          (t₂.eta * ∏ i : ι, (1 + t₂.beta i * pm1 (z i))) =
        t₁.eta * t₂.eta * ∏ i : ι, ((1 + t₁.beta i * t₂.beta i) + (t₁.beta i + t₂.beta i) * pm1 (z i)) := by
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ => hpair i
  rw [hrhs]
  by_cases hzero : ∃ i : ι, 1 + t₁.beta i * t₂.beta i = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    have hprod0 : (∏ i : ι, (1 + t₁.beta i * t₂.beta i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀
    have hab0 : t₁.beta i₀ + t₂.beta i₀ = 0 := by
      have hle := abs_add_le_one_add_mul_of_abs_le_one (t₁.beta_bound i₀) (t₂.beta_bound i₀)
      rw [hi₀] at hle
      exact abs_nonpos_iff.mp hle
    have hrhs0 : (∏ i : ι, ((1 + t₁.beta i * t₂.beta i) + (t₁.beta i + t₂.beta i) * pm1 (z i))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀, hab0])
    simp [hprod0, hrhs0]
  · push Not at hzero
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi := hzero i
    simp only [hi, ↓reduceIte]
    field_simp [hi]

/-- Pointwise addition of two `NonnegProductDecomp`s. -/
def NonnegProductDecomp.add {ι : Type*} [Fintype ι]
    (d₁ d₂ : NonnegProductDecomp ι) : NonnegProductDecomp ι :=
  ⟨d₁.terms ++ d₂.terms⟩

theorem NonnegProductDecomp.add_length {ι : Type*} [Fintype ι] :
    ∀ (d₁ d₂ : NonnegProductDecomp ι),
      (d₁.add d₂).terms.length = d₁.terms.length + d₂.terms.length := by
  intro d₁ d₂
  simp [NonnegProductDecomp.add]

theorem NonnegProductDecomp.add_eval {ι : Type*} [Fintype ι] :
    ∀ (d₁ d₂ : NonnegProductDecomp ι) (z : ι → Bool),
      (d₁.add d₂).eval z = d₁.eval z + d₂.eval z := by
  intro d₁ d₂ z
  simp [NonnegProductDecomp.add, NonnegProductDecomp.eval, List.map_append, List.sum_append]

/-- Pointwise multiplication of two `NonnegProductDecomp`s. -/
noncomputable def NonnegProductDecomp.mul {ι : Type*} [Fintype ι]
    (d₁ d₂ : NonnegProductDecomp ι) : NonnegProductDecomp ι :=
  ⟨d₁.terms.flatMap (fun t₁ => d₂.terms.map (fun t₂ => t₁.mul t₂))⟩

theorem NonnegProductDecomp.mul_length {ι : Type*} [Fintype ι] :
    ∀ (d₁ d₂ : NonnegProductDecomp ι),
      (d₁.mul d₂).terms.length = d₁.terms.length * d₂.terms.length := by
  intro d₁ d₂
  unfold NonnegProductDecomp.mul
  dsimp only
  induction d₁.terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
    ring

theorem NonnegProductDecomp.mul_eval {ι : Type*} [Fintype ι] :
    ∀ (d₁ d₂ : NonnegProductDecomp ι) (z : ι → Bool),
      (d₁.mul d₂).eval z = d₁.eval z * d₂.eval z := by
  intro d₁ d₂ z
  unfold NonnegProductDecomp.mul NonnegProductDecomp.eval
  dsimp only
  induction d₁.terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      ih, add_mul]
    congr 1
    clear ih ts
    induction d₂.terms with
    | nil => simp
    | cons u us ih₂ =>
      simp only [List.map_cons, List.sum_cons, NonnegProductTerm.mul_eval, ih₂, mul_add]

private lemma list_sum_mem_le {α : Type*} (l : List α) (f : α → ℝ)
    (hf : ∀ x ∈ l, 0 ≤ f x) {a : α} (ha : a ∈ l) : f a ≤ (l.map f).sum := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons] at ha hf ⊢
    rcases ha with rfl | hmem
    · have hxs : 0 ≤ (xs.map f).sum := by
        apply List.sum_nonneg
        intro y hy
        rcases List.mem_map.mp hy with ⟨u, hu, rfl⟩
        exact hf u (Or.inr hu)
      linarith
    · have hle := ih (fun u hu => hf u (Or.inr hu)) hmem
      have hx0 := hf x (Or.inl rfl)
      linarith

theorem modal_domination {ι : Type*} [Fintype ι] :
    ∀ (D : NonnegProductDecomp ι) (M : ℝ),
      (∀ z : ι → Bool, D.eval z ≤ M) →
      ∀ t ∈ D.terms, t.eta * ∏ i : ι, (1 + |t.beta i|) ≤ M := by
  intro D M hM t ht
  let z : ι → Bool := fun i => if 0 ≤ t.beta i then false else true
  have hz : ∀ i : ι, t.beta i * pm1 (z i) = |t.beta i| := fun i => by
    have hp : pm1 (z i) = strictSign (t.beta i) := by
      simp only [z, strictSign]
      split_ifs <;> simp
    rw [hp, mul_strictSign]
  have heval : t.eval z = t.eta * ∏ i : ι, (1 + |t.beta i|) := by
    unfold NonnegProductTerm.eval
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [hz i]
  have hle : t.eval z ≤ D.eval z :=
    list_sum_mem_le D.terms (fun s => s.eval z) (fun s _ => s.eval_nonneg z) ht
  exact (heval.symm.trans_le hle).trans (hM z)

/-- Canonical refinement weights `α(F) = (∏_{i ∈ F} h_i) * (∏_{i ∉ F} (1 - h_i))`. -/
noncomputable def alphaWt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ι → ℝ) (F : Finset ι) : ℝ :=
  (∏ i ∈ F, h i) * ∏ i ∈ Fᶜ, (1 - h i)

/-- Sign-aligned subcube factor `ρ_{F, σ}(z) = ∏_{i ∈ F} (1 + σ_i z_i)`. -/
noncomputable def rho {ι : Type*} [DecidableEq ι]
    (F : Finset ι) (σ : ι → ℝ) (z : ι → Bool) : ℝ :=
  ∏ i ∈ F, (1 + σ i * pm1 (z i))

theorem alphaWt_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (h : ι → ℝ) (F : Finset ι), (∀ i, 0 ≤ h i) → (∀ i, h i ≤ 1) → 0 ≤ alphaWt h F := by
  intro h F h0 h1
  exact mul_nonneg (Finset.prod_nonneg fun i _ => h0 i)
    (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (h1 i))

theorem canonical_refinement {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (β : ι → ℝ) (z : ι → Bool),
      ∏ i : ι, (1 + β i * pm1 (z i)) =
        ∑ F : Finset ι, alphaWt (fun i => |β i|) F * rho F (fun i => strictSign (β i)) z := by
  intro β z
  have hcoord : ∀ i : ι,
      1 + β i * pm1 (z i) =
        |β i| * (1 + strictSign (β i) * pm1 (z i)) + (1 - |β i|) := fun i => by
    rw [mul_add, mul_one, ← mul_assoc, strictSign_abs_mul]
    ring
  simp_rw [hcoord]
  rw [Fintype.prod_add (fun i => |β i| * (1 + strictSign (β i) * pm1 (z i))) (fun i => 1 - |β i|)]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [Finset.prod_mul_distrib]
  unfold alphaWt rho
  ring

theorem sum_alphaWt_mul_two_pow {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (h : ι → ℝ), ∑ F : Finset ι, alphaWt h F * (2 : ℝ) ^ F.card = ∏ i : ι, (1 + h i) := by
  intro h
  have hterm : ∀ F : Finset ι,
      alphaWt h F * (2 : ℝ) ^ F.card = (∏ i ∈ F, (2 * h i)) * ∏ i ∈ Fᶜ, (1 - h i) := fun F => by
    unfold alphaWt
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    ring
  simp_rw [hterm, ← Fintype.prod_add (fun i => 2 * h i) (fun i => 1 - h i)]
  refine Finset.prod_congr rfl fun i _ => by ring

theorem fourierCoeff_rho {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (F : Finset ι) (σ : ι → ℝ) (α : Finset ι),
      fourierCoeff (rho F σ) α = if α ⊆ F then ∏ i ∈ α, σ i else 0 := by
  intro F σ α
  have hrho : rho F σ = fun z => ∑ S ∈ F.powerset, (∏ i ∈ S, σ i) * chi S z := by
    funext z
    unfold rho chi
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib]
  rw [hrho, fourierCoeff_sum]
  simp_rw [fourierCoeff_smul, fourierCoeff_chi]
  split_ifs with hsub
  · have hmem : α ∈ F.powerset := Finset.mem_powerset.mpr hsub
    rw [Finset.sum_eq_single α]
    · simp
    · intro S _ hne
      simp [hne.symm]
    · intro habs
      exact absurd hmem habs
  · apply Finset.sum_eq_zero
    intro S hS
    have hne : α ≠ S := fun heq => hsub (Finset.mem_powerset.mp (heq ▸ hS))
    simp [hne]

end NonnegProduct

/-! ## Section 4: Graph Cuts & Shifted Tseitin Polynomial -/

section TseitinGraph

variable {V : Type*} [DecidableEq V]

/-- Edge-cut indicator: `true` iff `e` has exactly one endpoint in `U`. -/
def crosses (U : Finset V) (e : Sym2 V) : Bool :=
  Sym2.lift ⟨fun u v => xor (decide (u ∈ U)) (decide (v ∈ U)), fun _ _ => Bool.xor_comm _ _⟩ e

@[simp] lemma crosses_mk (U : Finset V) (u v : V) :
    crosses U s(u, v) = xor (decide (u ∈ U)) (decide (v ∈ U)) :=
  Sym2.lift_mk _ u v

variable [Fintype V]

/-- Subtype of edges present in `G.edgeFinset`. -/
abbrev Edge (G : SimpleGraph V) [DecidableRel G.Adj] := {e : Sym2 V // e ∈ G.edgeFinset}

/-- Finset of edges of `G` crossing the vertex cut `U`. -/
def cutEdges (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : Finset (Edge G) :=
  Finset.univ.filter (fun e => crosses U e.1 = true)

@[simp] lemma mem_cutEdges (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (e : Edge G) :
    e ∈ cutEdges G U ↔ crosses U e.1 = true := by
  simp [cutEdges]

theorem cutEdges_empty :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj], cutEdges G ∅ = ∅ := by
  intro G _
  ext ⟨e, _⟩
  induction e using Sym2.ind with
  | _ u v => simp [crosses_mk]

theorem cutEdges_compl :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V), cutEdges G Uᶜ = cutEdges G U := by
  intro G _ U
  ext ⟨e, _⟩
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_cutEdges, crosses_mk, Finset.mem_compl]
    by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;> simp [hu, hv]

theorem cutEdges_symmDiff :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (U₁ U₂ : Finset V),
      cutEdges G (symmDiff U₁ U₂) = symmDiff (cutEdges G U₁) (cutEdges G U₂) := by
  intro G _ U₁ U₂
  ext ⟨e, _⟩
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Finset.mem_symmDiff, mem_cutEdges, crosses_mk]
    by_cases h1u : u ∈ U₁ <;> by_cases h2u : u ∈ U₂ <;>
      by_cases h1v : v ∈ U₁ <;> by_cases h2v : v ∈ U₂ <;>
      simp [h1u, h2u, h1v, h2v]

theorem cutEdges_singleton_card :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (v : V), (cutEdges G {v}).card = G.degree v := by
  intro G _ v
  have hmem_iff : ∀ e : Edge G, e ∈ cutEdges G {v} ↔ e.1 ∈ G.incidenceFinset v := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u w =>
      have hadj : G.Adj u w := G.mem_edgeFinset.mp he
      have hne : u ≠ w := G.ne_of_adj hadj
      rw [mem_cutEdges, crosses_mk, G.incidenceFinset_eq_filter, Finset.mem_filter,
        Sym2.mem_iff]
      by_cases hu : u = v <;> by_cases hw : w = v
      · exact absurd (hu.trans hw.symm) hne
      · simp [hu, hw, hu ▸ hadj]
      · simp [hu, hw, hw ▸ hadj]
      · simp [hu, hw, Ne.symm hu, Ne.symm hw]
  have hmap : (cutEdges G {v}).map (Function.Embedding.subtype (· ∈ G.edgeFinset)) =
      G.incidenceFinset v := by
    ext x
    simp only [Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists]
    constructor
    · rintro ⟨y, hy, hcut, rfl⟩
      exact (hmem_iff ⟨y, hy⟩).mp hcut
    · intro hx
      have hx_edge : x ∈ G.edgeFinset := G.incidenceFinset_subset v hx
      exact ⟨x, hx_edge, (hmem_iff ⟨x, hx_edge⟩).mpr hx, rfl⟩
  rw [← G.card_incidenceFinset_eq_degree, ← hmap, Finset.card_map]

/-- Vertex violation indicator `B_v(z) = (1 - (-1)^{c(v)} χ_{δ({v})}(z)) / 2 ∈ {0, 1}`. -/
noncomputable def vertexViol (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → ZMod 2) (v : V) (z : Edge G → Bool) : ℝ :=
  (1 / 2 : ℝ) * (1 - paritySign (c v) * chi (cutEdges G {v}) z)

/-- Shifted Tseitin contradiction polynomial `T^ε(z) = (∑ v, B_v(z)) - ε`. -/
noncomputable def tseitinShift (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → ZMod 2) (ε : ℝ) (z : Edge G → Bool) : ℝ :=
  (∑ v : V, vertexViol G c v z) - ε

private lemma paritySign_mul_chi_cases {ι : Type*} [DecidableEq ι]
    (x : ZMod 2) (α : Finset ι) (z : ι → Bool) :
    paritySign x * chi α z = 1 ∨ paritySign x * chi α z = -1 := by
  have hx : paritySign x = 1 ∨ paritySign x = -1 := by
    rcases zmod2_cases x with rfl | rfl <;> simp
  have hchi : chi α z = 1 ∨ chi α z = -1 := by
    have hsq : (chi α z - 1) * (chi α z + 1) = 0 := by
      have h := chi_sq α z
      linarith
    rcases mul_eq_zero.mp hsq with h | h
    · left; linarith
    · right; linarith
  rcases hx with hx | hx <;> rcases hchi with hc | hc <;> simp [hx, hc]

private lemma vertexViol_zero_or_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → ZMod 2) (v : V) (z : Edge G → Bool) :
    vertexViol G c v z = 0 ∨ vertexViol G c v z = 1 := by
  unfold vertexViol
  rcases paritySign_mul_chi_cases (c v) (cutEdges G {v}) z with h | h <;> rw [h]
  · left; norm_num
  · right; norm_num

theorem vertexViol_nonneg :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 2) (v : V) (z : Edge G → Bool),
      0 ≤ vertexViol G c v z := by
  intro G _ c v z
  rcases vertexViol_zero_or_one G c v z with h | h <;> linarith

theorem vertexViol_le_one :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 2) (v : V) (z : Edge G → Bool),
      vertexViol G c v z ≤ 1 := by
  intro G _ c v z
  rcases vertexViol_zero_or_one G c v z with h | h <;> linarith

theorem tseitinShift_le :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 2) (ε : ℝ) (z : Edge G → Bool),
      tseitinShift G c ε z ≤ (Fintype.card V : ℝ) - ε := by
  intro G _ c ε z
  unfold tseitinShift
  have hsum : (∑ v : V, vertexViol G c v z) ≤ ∑ _v : V, (1 : ℝ) :=
    Finset.sum_le_sum fun v _ => vertexViol_le_one G c v z
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
  linarith

private lemma prod_chi_cutEdges_singleton (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (z : Edge G → Bool) :
    ∏ v ∈ S, chi (cutEdges G {v}) z = chi (cutEdges G S) z := by
  induction S using Finset.induction with
  | empty => simp [cutEdges_empty]
  | @insert v S hv ih =>
    have hins : insert v S = symmDiff S {v} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
      by_cases hx : x = v <;> simp [hx, hv]
    rw [Finset.prod_insert hv, mul_comm, ih, chi_mul, ← cutEdges_symmDiff, ← hins]

theorem tseitinShift_nonneg_of_odd :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 2) (ε : ℝ) (z : Edge G → Bool),
      (∑ v : V, c v) = 1 → ε ≤ 1 → 0 ≤ tseitinShift G c ε z := by
  intro G _ c ε z hodd hε
  have hprod_chi : (∏ v : V, chi (cutEdges G {v}) z) = 1 := by
    rw [prod_chi_cutEdges_singleton]
    have huniv : (Finset.univ : Finset V) = (∅ : Finset V)ᶜ := by ext; simp
    rw [huniv, cutEdges_compl, cutEdges_empty]
    exact chi_empty z
  have hprod_all : (∏ v : V, (paritySign (c v) * chi (cutEdges G {v}) z)) = -1 := by
    rw [Finset.prod_mul_distrib, ← paritySign_sum Finset.univ c, hodd, paritySign_one, hprod_chi,
      mul_one]
  have hex : ∃ v₀ : V, vertexViol G c v₀ z = 1 := by
    by_contra hno
    push Not at hno
    have hall : ∀ v : V, paritySign (c v) * chi (cutEdges G {v}) z = 1 := fun v => by
      have hv0 : vertexViol G c v z = 0 := by
        rcases vertexViol_zero_or_one G c v z with h | h
        · exact h
        · exact absurd h (hno v)
      unfold vertexViol at hv0
      linarith
    have hprod1 : (∏ v : V, (paritySign (c v) * chi (cutEdges G {v}) z)) = 1 :=
      Finset.prod_eq_one fun v _ => hall v
    linarith
  obtain ⟨v₀, hv₀⟩ := hex
  have hle : (1 : ℝ) ≤ ∑ v : V, vertexViol G c v z := by
    calc
      (1 : ℝ) = vertexViol G c v₀ z := hv₀.symm
      _ ≤ ∑ v : V, vertexViol G c v z :=
        Finset.single_le_sum (fun v _ => vertexViol_nonneg G c v z) (Finset.mem_univ v₀)
  unfold tseitinShift
  linarith

private lemma neg_one_pow_eq_paritySign (n : ℕ) :
    (-1 : ℝ) ^ n = paritySign (n : ZMod 2) := by
  induction n with
  | zero => simp
  | @succ n ih =>
    rw [pow_succ', ih, Nat.cast_succ, add_comm (n : ZMod 2) 1, paritySign_add, paritySign_one]

private lemma card_odd_subsets_of_pos {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (c₀ : ZMod 2) (hpos : 1 ≤ S.card) :
    (S.powerset.filter (fun T => c₀ + (T.card : ZMod 2) = 1)).card = 2 ^ (S.card - 1) := by
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hpos
  let oddSubsets : Finset (Finset ι) :=
    S.powerset.filter (fun T => c₀ + (T.card : ZMod 2) = 1)
  let evenSubsets : Finset (Finset ι) :=
    S.powerset.filter (fun T => c₀ + (T.card : ZMod 2) = 0)
  let toggle : Finset ι → Finset ι :=
    fun T => if e₀ ∈ T then T.erase e₀ else insert e₀ T
  have htoggle_mem : ∀ T ∈ S.powerset, toggle T ∈ S.powerset := by
    intro T hT
    have hTS := Finset.mem_powerset.mp hT
    rw [Finset.mem_powerset]
    dsimp only [toggle]
    split_ifs
    · exact (Finset.erase_subset e₀ T).trans hTS
    · exact Finset.insert_subset_iff.mpr ⟨he₀, hTS⟩
  have htoggle_inv : ∀ T, toggle (toggle T) = T := by
    intro T
    dsimp only [toggle]
    split_ifs with h1 h2 h3
    · exact absurd h2 (Finset.notMem_erase e₀ T)
    · exact Finset.insert_erase h1
    · exact Finset.erase_insert h1
    · exact absurd (Finset.mem_insert_self e₀ T) h3
  have htoggle_card : ∀ T, ((toggle T).card : ZMod 2) = (T.card : ZMod 2) + 1 := by
    intro T
    dsimp only [toggle]
    split_ifs with h1
    · have hc : (T.erase e₀).card + 1 = T.card := Finset.card_erase_add_one h1
      have hcast : ((T.erase e₀).card : ZMod 2) + 1 = (T.card : ZMod 2) := by
        simpa [Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast : ℕ → ZMod 2) hc
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      calc
        ((T.erase e₀).card : ZMod 2) = ((T.erase e₀).card : ZMod 2) + (1 + 1) := by rw [h11, add_zero]
        _ = (((T.erase e₀).card : ZMod 2) + 1) + 1 := by ring
        _ = (T.card : ZMod 2) + 1 := by rw [hcast]
    · rw [Finset.card_insert_of_notMem h1, Nat.cast_add, Nat.cast_one]
  have hbij : oddSubsets.card = evenSubsets.card := by
    refine Finset.card_bij (fun T _ => toggle T) ?_ ?_ ?_
    · intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hTP, hTc⟩
      refine Finset.mem_filter.mpr ⟨htoggle_mem T hTP, ?_⟩
      rw [htoggle_card, ← add_assoc, hTc]
      decide
    · intro T₁ _ T₂ _ hEq
      have h := congrArg toggle hEq
      simpa [htoggle_inv] using h
    · intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hTP, hTc⟩
      refine ⟨toggle T, Finset.mem_filter.mpr ⟨htoggle_mem T hTP, ?_⟩, htoggle_inv T⟩
      rw [htoggle_card, ← add_assoc, hTc, zero_add]
  have hdisj : Disjoint oddSubsets evenSubsets := by
    rw [Finset.disjoint_filter]
    intro T _ h1 h0
    rw [h1] at h0
    exact absurd h0 (by decide)
  have hunion : oddSubsets ∪ evenSubsets = S.powerset := by
    ext T
    simp only [oddSubsets, evenSubsets, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases zmod2_cases (c₀ + (T.card : ZMod 2)) with h0 | h1
      · exact Or.inr ⟨h, h0⟩
      · exact Or.inl ⟨h, h1⟩
  have hsum_card : oddSubsets.card + evenSubsets.card = 2 ^ S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_powerset]
  have hpow : 2 ^ S.card = 2 * 2 ^ (S.card - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
  change oddSubsets.card = 2 ^ (S.card - 1)
  omega

theorem vertexViol_decomp :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 2) (v : V),
      ∃ D : NonnegProductDecomp (Edge G),
        (∀ z : Edge G → Bool, D.eval z = vertexViol G c v z) ∧
        D.terms.length ≤ 2 ^ (G.degree v - 1) ∧
        (1 ≤ G.degree v → D.terms.length = 2 ^ (G.degree v - 1)) := by
  intro G _ c v
  let S : Finset (Edge G) := cutEdges G {v}
  let mkTerm : Finset (Edge G) → NonnegProductTerm (Edge G) := fun T =>
    { eta := (1 / 2 : ℝ) ^ S.card
      eta_nonneg := by positivity
      beta := fun e => if e ∈ S then (if e ∈ T then -1 else 1) else 0
      beta_bound := fun e => by split_ifs <;> norm_num }
  let oddSubsets : Finset (Finset (Edge G)) :=
    S.powerset.filter (fun T => c v + (T.card : ZMod 2) = 1)
  refine ⟨⟨oddSubsets.toList.map mkTerm⟩, ?_, ?_, ?_⟩
  · intro z
    let Tz : Finset (Edge G) := S.filter (fun e => z e = true)
    have hTz_mem : Tz ∈ S.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ S)
    have hterm_eval : ∀ T ∈ S.powerset,
        (mkTerm T).eval z = if T = Tz then (1 : ℝ) else 0 := by
      intro T hT
      have hTS : T ⊆ S := Finset.mem_powerset.mp hT
      unfold NonnegProductTerm.eval
      dsimp only [mkTerm]
      split_ifs with hEq
      · subst hEq
        have hprodS : (∏ e : Edge G, (1 + (if e ∈ S then if e ∈ Tz then (-1 : ℝ) else 1 else 0) * pm1 (z e))) =
            (2 : ℝ) ^ S.card := by
          rw [← Finset.prod_mul_prod_compl S]
          have h1 : (∏ e ∈ S, (1 + (if e ∈ S then if e ∈ Tz then (-1 : ℝ) else 1 else 0) * pm1 (z e))) =
              (2 : ℝ) ^ S.card := by
            rw [← Finset.prod_const (2 : ℝ)]
            refine Finset.prod_congr rfl fun e he => ?_
            have hez : e ∈ Tz ↔ z e = true := by simp [Tz, he]
            cases hzb : z e <;> simp [he, hez, hzb] <;> norm_num
          have h2 : (∏ e ∈ Sᶜ, (1 + (if e ∈ S then if e ∈ Tz then (-1 : ℝ) else 1 else 0) * pm1 (z e))) = 1 :=
            Finset.prod_eq_one fun e he => by simp [Finset.mem_compl.mp he]
          rw [h1, h2, mul_one]
        rw [hprodS]
        have hpow2 : (2 : ℝ) ^ S.card ≠ 0 := pow_ne_zero _ two_ne_zero
        rw [one_div, inv_pow, inv_mul_cancel₀ hpow2]
      · have hex : ∃ e₀ ∈ S, (e₀ ∈ T) ≠ (e₀ ∈ Tz) := by
          by_contra hno
          push Not at hno
          apply hEq
          ext e
          constructor
          · intro heT
            exact (hno e (hTS heT)).mp heT
          · intro heTz
            exact (hno e (Finset.filter_subset _ S heTz)).mpr heTz
        obtain ⟨e₀, he₀, hdiff⟩ := hex
        have hfac0 : 1 + (if e₀ ∈ S then if e₀ ∈ T then (-1 : ℝ) else 1 else 0) * pm1 (z e₀) = 0 := by
          have hez : e₀ ∈ Tz ↔ z e₀ = true := by simp [Tz, he₀]
          by_cases hT0 : e₀ ∈ T <;> cases hzb : z e₀
          · simp [he₀, hT0]
          · simp [hez, hT0, hzb] at hdiff
          · simp [hez, hT0, hzb] at hdiff
          · simp [he₀, hT0]
        rw [Finset.prod_eq_zero (Finset.mem_univ e₀) hfac0, mul_zero]
    have hchi_S : chi S z = paritySign (Tz.card : ZMod 2) := by
      unfold chi
      have hSsdiff : S \ Tz = S.filter (fun e => z e = false) := by
        ext e
        simp only [Finset.mem_sdiff, Finset.mem_filter, Tz]
        cases z e <;> simp
      rw [← Finset.prod_sdiff (Finset.filter_subset (fun e => z e = true) S), hSsdiff]
      have hTprod : (∏ e ∈ Tz, pm1 (z e)) = (-1 : ℝ) ^ Tz.card := by
        rw [← Finset.prod_const (-1 : ℝ)]
        refine Finset.prod_congr rfl fun e he => ?_
        have hze : z e = true := (Finset.mem_filter.mp he).2
        simp [hze]
      have hSprod : (∏ e ∈ S.filter (fun e => z e = false), pm1 (z e)) = 1 :=
        Finset.prod_eq_one fun e he => by simp [(Finset.mem_filter.mp he).2]
      change (∏ e ∈ S.filter (fun e => z e = false), pm1 (z e)) * (∏ e ∈ Tz, pm1 (z e)) = _
      rw [hSprod, one_mul, hTprod, neg_one_pow_eq_paritySign]
    have hD : (⟨oddSubsets.toList.map mkTerm⟩ : NonnegProductDecomp (Edge G)).eval z =
        ∑ T ∈ oddSubsets, (mkTerm T).eval z := by
      unfold NonnegProductDecomp.eval
      dsimp only
      rw [List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    rw [hD]
    have hsum_eq : (∑ T ∈ oddSubsets, (mkTerm T).eval z) = if Tz ∈ oddSubsets then 1 else 0 := by
      have hcong : ∑ T ∈ oddSubsets, (mkTerm T).eval z =
          ∑ T ∈ oddSubsets, (if T = Tz then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun T hT => hterm_eval T (Finset.mem_filter.mp hT).1
      rw [hcong, Finset.sum_ite_eq']
    rw [hsum_eq]
    unfold vertexViol
    rw [show cutEdges G {v} = S from rfl, hchi_S, ← paritySign_add]
    simp only [oddSubsets, Finset.mem_filter, hTz_mem, true_and]
    rcases zmod2_cases (c v + (Tz.card : ZMod 2)) with h0 | h1
    · simp [h0]
    · simp [h1]; norm_num
  · have hcard_S : S.card = G.degree v := cutEdges_singleton_card G v
    have hlen : (oddSubsets.toList.map mkTerm).length = oddSubsets.card := by
      rw [List.length_map, ← Multiset.coe_card, Finset.coe_toList]
      rfl
    rw [hlen, ← hcard_S]
    by_cases hpos : 1 ≤ S.card
    · exact (card_odd_subsets_of_pos S (c v) hpos).le
    · have hzero : S.card = 0 := by omega
      have hSempty : S = ∅ := Finset.card_eq_zero.mp hzero
      have hsub : oddSubsets ⊆ {∅} := by
        intro T hT
        have hTP := (Finset.mem_filter.mp hT).1
        rw [hSempty, Finset.powerset_empty] at hTP
        exact hTP
      calc
        oddSubsets.card ≤ ({∅} : Finset (Finset (Edge G))).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton ∅
        _ = 2 ^ (S.card - 1) := by rw [hzero]; norm_num
  · intro hdeg
    have hcard_S : S.card = G.degree v := cutEdges_singleton_card G v
    have hlen : (oddSubsets.toList.map mkTerm).length = oddSubsets.card := by
      rw [List.length_map, ← Multiset.coe_card, Finset.coe_toList]
      rfl
    rw [hlen, ← hcard_S]
    exact card_odd_subsets_of_pos S (c v) (hcard_S.symm ▸ hdeg)

end TseitinGraph

end AMCTseitinThreshold
