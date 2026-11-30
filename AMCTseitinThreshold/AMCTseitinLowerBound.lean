import AMCTseitinThreshold.AMCModel
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# AMCTseitinThreshold.AMCTseitinLowerBound: Cut-Sparse Fourier Lower Bound for Shifted Tseitin (Theorem A1 & Corollary A1.1)

## Mathematical Context
- **`arXiv:2611.01055v1` / `ECCC TR26-305` (Fedor Part, *Nonnegative Rank Bounds for the Algebraic Monotone Calculus*):**
  - `§3.4 Theorem 3.24` & `§5 OP #3`: Tseitin exponential lower bound for `k`-edge-connected
    bounded-degree edge-expanding graphs (`k ≥ 3`, degree `≤ d`, expansion `h > 2d/n`).
  - Uses `AMCTseitinThreshold.AMCModel` primitives (`NonnegProductDecomp`, `modal_domination`,
    `canonical_refinement`, `sum_alphaWt_mul_two_pow`, `fourierCoeff_rho`, `cutEdges`,
    `tseitinShift`, `tseitinShift_le`).

## Module Scope (`AMCTseitinThreshold`)
1. `smallCuts` & `cutFunctional` (linear cut Fourier test functional).
2. Connectedness cut-injectivity (`cutEdges_eq_imp`, `cutEdges_injOn_smallCuts`).
3. `IsKEdgeConnected` (`4 ≤ |V|` for `k ≥ 3`, `|V| ≥ 2`) & `cutFunctional_tseitinShift`.
-/

namespace AMCTseitinThreshold

open Finset

/-! ## Section 1: Small Cuts & Cut Fourier Functional -/

section CutFunctional

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Vertex subsets of strictly less than half the vertices with cut size at most `d`. -/
def smallCuts (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Finset (Finset V) :=
  Finset.univ.filter (fun U => 2 * U.card < Fintype.card V ∧ (cutEdges G U).card ≤ d)

lemma mem_smallCuts (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (U : Finset V) :
    U ∈ smallCuts G d ↔ 2 * U.card < Fintype.card V ∧ (cutEdges G U).card ≤ d := by
  simp [smallCuts]

/-- Signed cut Fourier functional `L(g) = ∑_{U ∈ smallCuts G d} (-1)^{c(U)} ĝ(δ(U))`. -/
noncomputable def cutFunctional (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → ZMod 2) (d : ℕ) (g : (Edge G → Bool) → ℝ) : ℝ :=
  ∑ U ∈ smallCuts G d, paritySign (∑ v ∈ U, c v) * fourierCoeff g (cutEdges G U)

theorem cutFunctional_add :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 2) (d : ℕ)
      (g₁ g₂ : (Edge G → Bool) → ℝ),
      cutFunctional G c d (fun z => g₁ z + g₂ z) =
        cutFunctional G c d g₁ + cutFunctional G c d g₂ := by
  intro G _ c d g₁ g₂
  simp only [cutFunctional, fourierCoeff_add, mul_add, Finset.sum_add_distrib]

theorem cutFunctional_sub :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 2) (d : ℕ)
      (g₁ g₂ : (Edge G → Bool) → ℝ),
      cutFunctional G c d (fun z => g₁ z - g₂ z) =
        cutFunctional G c d g₁ - cutFunctional G c d g₂ := by
  intro G _ c d g₁ g₂
  simp only [cutFunctional, fourierCoeff_sub, mul_sub, Finset.sum_sub_distrib]

theorem cutFunctional_smul :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 2) (d : ℕ)
      (a : ℝ) (g : (Edge G → Bool) → ℝ),
      cutFunctional G c d (fun z => a * g z) = a * cutFunctional G c d g := by
  intro G _ c d a g
  simp only [cutFunctional, fourierCoeff_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => by ring

theorem cutFunctional_sum {κ : Type*} :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 2) (d : ℕ)
      (s : Finset κ) (f : κ → (Edge G → Bool) → ℝ),
      cutFunctional G c d (fun z => ∑ k ∈ s, f k z) =
        ∑ k ∈ s, cutFunctional G c d (f k) := by
  intro G _ c d s f
  simp only [cutFunctional, fourierCoeff_sum, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem cutFunctional_list_sum :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 2) (d : ℕ)
      (ts : List (NonnegProductTerm (Edge G))),
      cutFunctional G c d (fun z => (ts.map (fun t => t.eval z)).sum) =
        (ts.map (fun t => cutFunctional G c d t.eval)).sum := by
  intro G _ c d ts
  induction ts with
  | nil =>
    simp [cutFunctional, fourierCoeff_const]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, cutFunctional_add, ih]

end CutFunctional

/-! ## Section 2: Cut-Injectivity & `cutFunctional_tseitinShift` -/

section CutInjectivity

variable {V : Type*} [DecidableEq V] [Fintype V]

private lemma walk_mem_of_cutEdges_empty {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} (hcut : cutEdges G U = ∅) {u v : V} (p : G.Walk u v) (hu : u ∈ U) :
    v ∈ U := by
  induction p with
  | nil => exact hu
  | @cons u w v hadj q ih =>
    apply ih
    let e : Edge G := ⟨s(u, w), G.mem_edgeFinset.mpr hadj⟩
    have he : e ∉ cutEdges G U := by
      rw [hcut]
      exact Finset.notMem_empty e
    rw [mem_cutEdges, crosses_mk] at he
    by_cases hw : w ∈ U
    · exact hw
    · simp [hu, hw] at he

theorem cutEdges_eq_empty_imp :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V),
      G.Connected → cutEdges G U = ∅ → U = ∅ ∨ U = Finset.univ := by
  intro G _ U hconn hcut
  by_cases hU : U = ∅
  · exact Or.inl hU
  · right
    obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hU
    ext v
    simp only [Finset.mem_univ, iff_true]
    exact (hconn u₀ v).elim fun p => walk_mem_of_cutEdges_empty hcut p hu₀

theorem cutEdges_eq_imp :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (U₁ U₂ : Finset V),
      G.Connected → cutEdges G U₁ = cutEdges G U₂ → U₁ = U₂ ∨ U₁ = U₂ᶜ := by
  intro G _ U₁ U₂ hconn heq
  have hsymm : cutEdges G (symmDiff U₁ U₂) = ∅ := by
    rw [cutEdges_symmDiff, heq, symmDiff_self]
    rfl
  rcases cutEdges_eq_empty_imp G (symmDiff U₁ U₂) hconn hsymm with h0 | huniv
  · left
    ext v
    have hv : v ∉ symmDiff U₁ U₂ := by
      rw [h0]
      exact Finset.notMem_empty v
    simp only [Finset.mem_symmDiff] at hv
    tauto
  · right
    ext v
    have hv : v ∈ symmDiff U₁ U₂ := by
      rw [huniv]
      exact Finset.mem_univ v
    rw [Finset.mem_symmDiff] at hv
    rw [Finset.mem_compl]
    tauto

theorem cutEdges_injOn_smallCuts :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      G.Connected → Set.InjOn (cutEdges G) (smallCuts G d : Set (Finset V)) := by
  intro G _ d hconn U₁ hU₁ U₂ hU₂ heq
  rw [Finset.mem_coe, mem_smallCuts] at hU₁ hU₂
  rcases cutEdges_eq_imp G U₁ U₂ hconn heq with h1 | h2
  · exact h1
  · exfalso
    have hc : U₁.card = Fintype.card V - U₂.card := by
      rw [h2, Finset.card_compl]
    have hle : U₂.card ≤ Fintype.card V := Finset.card_le_univ U₂
    omega

/-- `G` is `k`-edge-connected if every nontrivial vertex cut crosses at least `k` edges. -/
def IsKEdgeConnected (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∀ S : Finset V, 0 < S.card → S.card < Fintype.card V → k ≤ (cutEdges G S).card

theorem card_ge_four_of_isKEdgeConnected :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
      2 ≤ Fintype.card V → 3 ≤ k → IsKEdgeConnected G k → 4 ≤ Fintype.card V := by
  intro G _ k hn hk hkconn
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := hne
  have h1 : 0 < ({v} : Finset V).card := by simp
  have hlt : ({v} : Finset V).card < Fintype.card V := by simp; omega
  have hcut : k ≤ (cutEdges G {v}).card := hkconn {v} h1 hlt
  rw [cutEdges_singleton_card] at hcut
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    rw [Finset.mem_erase]
    exact ⟨(G.ne_of_adj hw).symm, Finset.mem_univ w⟩
  have hdeg_le : G.degree v ≤ Fintype.card V - 1 := by
    rw [← G.card_neighborFinset_eq_degree]
    calc
      (G.neighborFinset v).card ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
      _ = Fintype.card V - 1 := Finset.card_erase_of_mem (Finset.mem_univ v)
  omega

private lemma fourierCoeff_tseitinShift_cut {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : V → ZMod 2) (d : ℕ) (ε : ℝ) (hconn : G.Connected) (hn : 4 ≤ Fintype.card V)
    {U : Finset V} (hU : U ∈ smallCuts G d) :
    fourierCoeff (tseitinShift G c ε) (cutEdges G U) =
      (if U = ∅ then (Fintype.card V : ℝ) / 2 - ε else 0) -
        ∑ v : V, if U = {v} then (1 / 2 : ℝ) * paritySign (c v) else 0 := by
  have hU_mem := (mem_smallCuts G d U).mp hU
  have hemp : cutEdges G U = ∅ ↔ U = ∅ := by
    constructor
    · intro h
      rcases cutEdges_eq_empty_imp G U hconn h with rfl | huniv
      · rfl
      · exfalso
        have hlt := hU_mem.1
        rw [huniv, Finset.card_univ] at hlt
        omega
    · rintro rfl
      exact cutEdges_empty G
  have hsing : ∀ v : V, cutEdges G U = cutEdges G {v} ↔ U = {v} := by
    intro v
    constructor
    · intro h
      rcases cutEdges_eq_imp G U {v} hconn h with h1 | h2
      · exact h1
      · exfalso
        have hlt := hU_mem.1
        have hc : U.card = Fintype.card V - 1 := by
          rw [h2, Finset.card_compl, Finset.card_singleton]
        omega
    · rintro rfl
      rfl
  unfold tseitinShift
  rw [fourierCoeff_sub, fourierCoeff_sum, fourierCoeff_const]
  simp_rw [hemp]
  have hvv : ∀ v : V,
      fourierCoeff (vertexViol G c v) (cutEdges G U) =
        (if U = ∅ then (1 / 2 : ℝ) else 0) -
          (if U = {v} then (1 / 2 : ℝ) * paritySign (c v) else 0) := by
    intro v
    have hfun : vertexViol G c v =
        fun z => (1 / 2 : ℝ) - ((1 / 2 : ℝ) * paritySign (c v)) * chi (cutEdges G {v}) z := by
      funext z
      unfold vertexViol
      ring
    rw [hfun, fourierCoeff_sub, fourierCoeff_const, fourierCoeff_smul, fourierCoeff_chi]
    simp_rw [hemp, hsing v]
    split_ifs <;> ring
  simp_rw [hvv, Finset.sum_sub_distrib]
  by_cases hU0 : U = ∅
  · simp [hU0]
    ring
  · simp [hU0]

theorem cutFunctional_tseitinShift :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 2) (d : ℕ) (ε : ℝ),
      G.Connected → 4 ≤ Fintype.card V → (∀ v, G.degree v ≤ d) →
      cutFunctional G c d (tseitinShift G c ε) = -ε := by
  intro G _ c d ε hconn hn hdeg
  unfold cutFunctional
  have hterm : ∀ U ∈ smallCuts G d,
      paritySign (∑ w ∈ U, c w) * fourierCoeff (tseitinShift G c ε) (cutEdges G U) =
        (if U = ∅ then (Fintype.card V : ℝ) / 2 - ε else 0) -
          ∑ v : V, if U = {v} then (1 / 2 : ℝ) * (paritySign (∑ w ∈ U, c w) * paritySign (c v)) else 0 := by
    intro U hU
    rw [fourierCoeff_tseitinShift_cut c d ε hconn hn hU, mul_sub, Finset.mul_sum]
    congr 1
    · split_ifs with hU0
      · subst hU0; simp
      · simp
    · refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have h0_mem : (∅ : Finset V) ∈ smallCuts G d := by
    rw [mem_smallCuts, cutEdges_empty]
    simp; omega
  have hfirst :
      (∑ U ∈ smallCuts G d, if U = ∅ then (Fintype.card V : ℝ) / 2 - ε else 0) =
        (Fintype.card V : ℝ) / 2 - ε := by
    rw [Finset.sum_ite_eq' (smallCuts G d) (∅ : Finset V)]
    simp [h0_mem]
  have hsecond :
      (∑ U ∈ smallCuts G d,
          ∑ v : V, if U = {v} then (1 / 2 : ℝ) * (paritySign (∑ w ∈ U, c w) * paritySign (c v)) else 0) =
        (Fintype.card V : ℝ) / 2 := by
    rw [Finset.sum_comm]
    have hinner : ∀ v : V,
        (∑ U ∈ smallCuts G d,
            if U = {v} then (1 / 2 : ℝ) * (paritySign (∑ w ∈ U, c w) * paritySign (c v)) else 0) =
          (1 / 2 : ℝ) := by
      intro v
      have hv_mem : ({v} : Finset V) ∈ smallCuts G d := by
        rw [mem_smallCuts, cutEdges_singleton_card]
        exact ⟨by simp; omega, hdeg v⟩
      rw [Finset.sum_ite_eq' (smallCuts G d) ({v} : Finset V)]
      simp only [hv_mem, ↓reduceIte, Finset.sum_singleton]
      have hsq : paritySign (c v) * paritySign (c v) = 1 := by
        rw [← sq, paritySign_sq]
      rw [hsq, mul_one]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hfirst, hsecond]
  ring

end CutInjectivity

/-! ## Section 3: Edge Deletion, Components, and `cutFunctional (rho F σ)` -/

section GraphDeletion

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Subgraph obtained by deleting all edges in `F : Finset (Edge G)`. -/
def delGraph (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset (Edge G)) : SimpleGraph V where
  Adj u v := ∃ h : G.Adj u v, (⟨s(u, v), G.mem_edgeFinset.mpr h⟩ : Edge G) ∉ F
  symm := ⟨by
    rintro u v ⟨h, hmem⟩
    refine ⟨h.symm, ?_⟩
    simpa [Sym2.eq_swap] using hmem⟩
  loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩

noncomputable instance instFintypeDelGraphConnectedComponent
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset (Edge G)) :
    Fintype (delGraph G F).ConnectedComponent :=
  Fintype.ofFinite _

noncomputable instance instDecidableEqDelGraphConnectedComponent
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset (Edge G)) :
    DecidableEq (delGraph G F).ConnectedComponent :=
  Classical.decEq _

/-- Vertex set of a connected component `C` of `delGraph G F`. -/
noncomputable def compVerts {G : SimpleGraph V} [DecidableRel G.Adj] {F : Finset (Edge G)}
    (C : (delGraph G F).ConnectedComponent) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => (delGraph G F).connectedComponentMk v = C)

/-- Number of connected components of `delGraph G F`. -/
noncomputable def p {G : SimpleGraph V} [DecidableRel G.Adj] (F : Finset (Edge G)) : ℕ :=
  Fintype.card (delGraph G F).ConnectedComponent

omit [DecidableEq V] in
lemma mem_compVerts {G : SimpleGraph V} [DecidableRel G.Adj] {F : Finset (Edge G)}
    (C : (delGraph G F).ConnectedComponent) (v : V) :
    v ∈ compVerts C ↔ (delGraph G F).connectedComponentMk v = C := by
  classical
  simp [compVerts]

omit [DecidableEq V] in
lemma compVerts_nonempty {G : SimpleGraph V} [DecidableRel G.Adj] {F : Finset (Edge G)}
    (C : (delGraph G F).ConnectedComponent) : (compVerts C).Nonempty := by
  obtain ⟨v, hv⟩ := C.exists_rep
  exact ⟨v, (mem_compVerts C v).mpr hv⟩

omit [DecidableEq V] in
lemma compVerts_disjoint {G : SimpleGraph V} [DecidableRel G.Adj] {F : Finset (Edge G)}
    {C₁ C₂ : (delGraph G F).ConnectedComponent} (hne : C₁ ≠ C₂) :
    Disjoint (compVerts C₁) (compVerts C₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_compVerts] at hv₁ hv₂
  exact hne (hv₁.symm.trans hv₂)

lemma sum_card_compVerts {G : SimpleGraph V} [DecidableRel G.Adj] (F : Finset (Edge G)) :
    ∑ C : (delGraph G F).ConnectedComponent, (compVerts C).card = Fintype.card V := by
  have huniv :
      (Finset.univ : Finset (delGraph G F).ConnectedComponent).biUnion compVerts = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨(delGraph G F).connectedComponentMk v, (mem_compVerts _ v).mpr rfl⟩
  rw [← Finset.card_univ, ← huniv, Finset.card_biUnion]
  intro C₁ _ C₂ _ hne
  exact compVerts_disjoint hne

theorem cutEdges_subset_iff_delGraph :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset (Edge G)) (U : Finset V),
      cutEdges G U ⊆ F ↔ ∀ u v, (delGraph G F).Adj u v → (u ∈ U ↔ v ∈ U) := by
  intro G _ F U
  constructor
  · intro hsub u v ⟨hadj, hnotF⟩
    let e : Edge G := ⟨s(u, v), G.mem_edgeFinset.mpr hadj⟩
    have he : e ∉ cutEdges G U := fun hm => hnotF (hsub hm)
    rw [mem_cutEdges, crosses_mk] at he
    by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;> simp [hu, hv] at he ⊢
  · intro hadj e he
    rcases e with ⟨e₀, he₀⟩
    induction e₀ using Sym2.ind with
    | _ u v =>
      have hadjG : G.Adj u v := G.mem_edgeFinset.mp he₀
      rw [mem_cutEdges, crosses_mk] at he
      by_contra hnotF
      have hdel : (delGraph G F).Adj u v := ⟨hadjG, hnotF⟩
      have hiff := hadj u v hdel
      by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;> simp [hu, hv] at he hiff

lemma cutEdges_compVerts_subset {G : SimpleGraph V} [DecidableRel G.Adj] {F : Finset (Edge G)}
    (C : (delGraph G F).ConnectedComponent) : cutEdges G (compVerts C) ⊆ F := by
  rw [cutEdges_subset_iff_delGraph]
  intro u v hadj
  simp only [mem_compVerts]
  have heq := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
  exact ⟨fun h => heq.symm.trans h, fun h => heq.trans h⟩

theorem sum_card_cutEdges_compVerts_le :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset (Edge G)),
      ∑ C : (delGraph G F).ConnectedComponent, (cutEdges G (compVerts C)).card ≤ 2 * F.card := by
  intro G _ F
  classical
  have hcard : ∀ C : (delGraph G F).ConnectedComponent,
      (cutEdges G (compVerts C)).card =
        ∑ e ∈ F, if e ∈ cutEdges G (compVerts C) then 1 else 0 := by
    intro C
    have hfilt : F.filter (fun e => e ∈ cutEdges G (compVerts C)) = cutEdges G (compVerts C) := by
      ext e
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      intro he
      exact cutEdges_compVerts_subset C he
    conv_lhs => rw [← hfilt]
    rw [Finset.card_filter]
  simp_rw [hcard]
  rw [Finset.sum_comm]
  have heach : ∀ e ∈ F,
      (∑ C : (delGraph G F).ConnectedComponent,
          if e ∈ cutEdges G (compVerts C) then 1 else 0) ≤ 2 := by
    rintro ⟨e₀, he₀⟩ _
    induction e₀ using Sym2.ind with
    | _ u v =>
      let Cu := (delGraph G F).connectedComponentMk u
      let Cv := (delGraph G F).connectedComponentMk v
      have hsub :
          (Finset.univ.filter (fun C : (delGraph G F).ConnectedComponent =>
            (⟨s(u, v), he₀⟩ : Edge G) ∈ cutEdges G (compVerts C))) ⊆ {Cu, Cv} := by
        intro C hC
        rw [Finset.mem_filter] at hC
        have hcr := (mem_cutEdges G (compVerts C) _).mp hC.2
        rw [crosses_mk] at hcr
        simp only [mem_compVerts, Cu, Cv, Finset.mem_insert, Finset.mem_singleton] at hcr ⊢
        by_cases h1 : (delGraph G F).connectedComponentMk u = C <;>
          by_cases h2 : (delGraph G F).connectedComponentMk v = C
        · exact Or.inl h1.symm
        · exact Or.inl h1.symm
        · exact Or.inr h2.symm
        · simp [h1, h2] at hcr
      rw [← Finset.card_filter]
      calc
        (Finset.univ.filter (fun C : (delGraph G F).ConnectedComponent =>
            (⟨s(u, v), he₀⟩ : Edge G) ∈ cutEdges G (compVerts C))).card
          ≤ ({Cu, Cv} : Finset _).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
  calc
    (∑ e ∈ F, ∑ C : (delGraph G F).ConnectedComponent,
        if e ∈ cutEdges G (compVerts C) then 1 else 0)
      ≤ ∑ _e ∈ F, 2 := Finset.sum_le_sum heach
    _ = 2 * F.card := by simp [mul_comm]

/-- Union of vertex sets of a collection `I` of connected components of `delGraph G F`. -/
noncomputable def unionComps {G : SimpleGraph V} [DecidableRel G.Adj] {F : Finset (Edge G)}
    (I : Finset (delGraph G F).ConnectedComponent) : Finset V :=
  I.biUnion compVerts

lemma mem_unionComps {G : SimpleGraph V} [DecidableRel G.Adj] {F : Finset (Edge G)}
    (I : Finset (delGraph G F).ConnectedComponent) (v : V) :
    v ∈ unionComps I ↔ (delGraph G F).connectedComponentMk v ∈ I := by
  simp only [unionComps, Finset.mem_biUnion, mem_compVerts]
  constructor
  · rintro ⟨C, hC, rfl⟩
    exact hC
  · intro hv
    exact ⟨_, hv, rfl⟩

lemma unionComps_compl {G : SimpleGraph V} [DecidableRel G.Adj] {F : Finset (Edge G)}
    (I : Finset (delGraph G F).ConnectedComponent) : unionComps Iᶜ = (unionComps I)ᶜ := by
  ext v
  simp [mem_unionComps]

lemma unionComps_injective {G : SimpleGraph V} [DecidableRel G.Adj] {F : Finset (Edge G)} :
    Function.Injective (unionComps (G := G) (F := F)) := by
  intro I₁ I₂ hEq
  ext C
  obtain ⟨v, hv⟩ := compVerts_nonempty C
  rw [mem_compVerts] at hv
  have hv1 : v ∈ unionComps I₁ ↔ v ∈ unionComps I₂ := by rw [hEq]
  simpa [mem_unionComps, hv] using hv1

private lemma walk_mem_of_delGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {F : Finset (Edge G)} {U : Finset V} (hcut : cutEdges G U ⊆ F)
    {u v : V} (q : (delGraph G F).Walk u v) (hu : u ∈ U) : v ∈ U := by
  have hadj := (cutEdges_subset_iff_delGraph G F U).mp hcut
  induction q with
  | nil => exact hu
  | @cons u w v hq _ ih => exact ih ((hadj u w hq).mp hu)

lemma exists_unionComps_of_cutEdges_subset {G : SimpleGraph V} [DecidableRel G.Adj]
    {F : Finset (Edge G)} {U : Finset V} (hcut : cutEdges G U ⊆ F) :
    ∃ I : Finset (delGraph G F).ConnectedComponent, unionComps I = U := by
  classical
  refine ⟨Finset.univ.filter (fun C => compVerts C ⊆ U), ?_⟩
  ext v
  rw [mem_unionComps, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro hsub
    exact hsub ((mem_compVerts _ v).mpr rfl)
  · intro hv w hw
    rw [mem_compVerts] at hw
    have hr : (delGraph G F).Reachable v w :=
      SimpleGraph.ConnectedComponent.exact hw.symm
    exact hr.elim fun q => walk_mem_of_delGraph hcut q hv

lemma cutEdges_unionComps_subset {G : SimpleGraph V} [DecidableRel G.Adj]
    {F : Finset (Edge G)} (I : Finset (delGraph G F).ConnectedComponent) :
    cutEdges G (unionComps I) ⊆ F := by
  rw [cutEdges_subset_iff_delGraph]
  intro u v hadj
  simp only [mem_unionComps, SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj]

private lemma prod_symmDiff_of_sq_eq_one {ι : Type*} [DecidableEq ι]
    (α β : Finset ι) (σ : ι → ℝ) (hσ : ∀ i, σ i ^ 2 = 1) :
    ∏ i ∈ symmDiff α β, σ i = (∏ i ∈ α, σ i) * (∏ i ∈ β, σ i) := by
  have hαs : α \ (α ∩ β) = α \ β := by ext; simp
  have hβs : β \ (α ∩ β) = β \ α := by ext; simp
  have hα : ∏ i ∈ α, σ i = (∏ i ∈ α \ β, σ i) * ∏ i ∈ α ∩ β, σ i := by
    rw [← Finset.prod_sdiff (Finset.inter_subset_left : α ∩ β ⊆ α), hαs, mul_comm]
  have hβ : ∏ i ∈ β, σ i = (∏ i ∈ β \ α, σ i) * ∏ i ∈ α ∩ β, σ i := by
    rw [← Finset.prod_sdiff (Finset.inter_subset_right : α ∩ β ⊆ β), hβs, mul_comm]
  rw [hα, hβ]
  symm
  calc
    ((∏ i ∈ α \ β, σ i) * ∏ i ∈ α ∩ β, σ i) * ((∏ i ∈ β \ α, σ i) * ∏ i ∈ α ∩ β, σ i)
      = ((∏ i ∈ α \ β, σ i) * ∏ i ∈ β \ α, σ i) *
          ((∏ i ∈ α ∩ β, σ i) * ∏ i ∈ α ∩ β, σ i) := by ring
    _ = (∏ i ∈ (α \ β) ∪ (β \ α), σ i) * ∏ i ∈ α ∩ β, (σ i * σ i) := by
          rw [Finset.prod_union disjoint_sdiff_sdiff, Finset.prod_mul_distrib]
    _ = ∏ i ∈ symmDiff α β, σ i := by
          have h1 : (∏ i ∈ α ∩ β, σ i * σ i) = 1 :=
            Finset.prod_eq_one fun i _ => by rw [← sq]; exact hσ i
          rw [h1, mul_one, symmDiff_def]

private lemma prod_cutEdges_unionComps {G : SimpleGraph V} [DecidableRel G.Adj]
    {F : Finset (Edge G)} (I : Finset (delGraph G F).ConnectedComponent)
    (σ : Edge G → ℝ) (hσ : ∀ e, σ e ^ 2 = 1) :
    ∏ e ∈ cutEdges G (unionComps I), σ e = ∏ C ∈ I, ∏ e ∈ cutEdges G (compVerts C), σ e := by
  classical
  induction I using Finset.induction with
  | empty =>
    have hemp : unionComps (∅ : Finset (delGraph G F).ConnectedComponent) = ∅ := by
      ext v; simp [mem_unionComps]
    simp [hemp, cutEdges_empty]
  | @insert C I hCI ih =>
    have hsymm : unionComps (insert C I) = symmDiff (compVerts C) (unionComps I) := by
      ext v
      simp only [mem_unionComps, Finset.mem_insert, Finset.mem_symmDiff, mem_compVerts]
      by_cases h1 : (delGraph G F).connectedComponentMk v = C <;>
        by_cases h2 : (delGraph G F).connectedComponentMk v ∈ I
      · exact absurd (h1 ▸ h2) hCI
      · simp [h1, hCI]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [hsymm, cutEdges_symmDiff, prod_symmDiff_of_sq_eq_one _ _ _ hσ, ih, Finset.prod_insert hCI]

private lemma existsUnique_giant_component {G : SimpleGraph V} [DecidableRel G.Adj]
    {F : Finset (Edge G)} {d : ℕ} {h : ℝ}
    (hF : F.card ≤ d)
    (hexp : ∀ S : Finset V, 0 < S.card → 2 * S.card ≤ Fintype.card V →
      h * (S.card : ℝ) ≤ ((cutEdges G S).card : ℝ))
    (hdh : 2 * (d : ℝ) < h * (Fintype.card V : ℝ)) :
    ∃! B : (delGraph G F).ConnectedComponent, Fintype.card V < 2 * (compVerts B).card := by
  have hnot : ¬ ∀ C : (delGraph G F).ConnectedComponent, 2 * (compVerts C).card ≤ Fintype.card V := by
    intro hall
    have hsum_exp :
        ∑ C : (delGraph G F).ConnectedComponent, h * ((compVerts C).card : ℝ) ≤
          ∑ C : (delGraph G F).ConnectedComponent, ((cutEdges G (compVerts C)).card : ℝ) := by
      refine Finset.sum_le_sum fun C _ => ?_
      exact hexp (compVerts C) (compVerts_nonempty C).card_pos (hall C)
    have hsum_lhs :
        ∑ C : (delGraph G F).ConnectedComponent, h * ((compVerts C).card : ℝ) =
          h * (Fintype.card V : ℝ) := by
      rw [← Finset.mul_sum]
      congr 1
      exact_mod_cast sum_card_compVerts F
    have hsum_rhs :
        ∑ C : (delGraph G F).ConnectedComponent, ((cutEdges G (compVerts C)).card : ℝ) ≤
          2 * (d : ℝ) := by
      have hle2F :
          ∑ C : (delGraph G F).ConnectedComponent, ((cutEdges G (compVerts C)).card : ℝ) ≤
            2 * (F.card : ℝ) := by
        exact_mod_cast sum_card_cutEdges_compVerts_le G F
      have hFd : (F.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hF
      linarith
    linarith
  push Not at hnot
  obtain ⟨B, hB⟩ := hnot
  refine ⟨B, hB, ?_⟩
  intro B' hB'
  by_contra hne
  have hdisj := compVerts_disjoint hne
  have hle : (compVerts B').card + (compVerts B).card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  omega

theorem cutFunctional_rho_nonneg_of_le :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 2) (d : ℕ)
      (F : Finset (Edge G)) (σ : Edge G → ℝ) (h : ℝ),
      F.card ≤ d → 0 < h →
      (∀ S : Finset V, 0 < S.card → 2 * S.card ≤ Fintype.card V →
        h * (S.card : ℝ) ≤ ((cutEdges G S).card : ℝ)) →
      2 * (d : ℝ) < h * (Fintype.card V : ℝ) →
      (∀ e, σ e ^ 2 = 1) →
      0 ≤ cutFunctional G c d (rho F σ) := by
  intro G _ c d F σ h hF _hh hexp hdh hσ
  classical
  obtain ⟨B, hB, _hBuniq⟩ := existsUnique_giant_component hF hexp hdh
  let nonGiantComps : Finset (delGraph G F).ConnectedComponent := Finset.univ.erase B
  let filtCuts : Finset (Finset V) := (smallCuts G d).filter (fun U => cutEdges G U ⊆ F)
  have hcf_eq :
      cutFunctional G c d (rho F σ) =
        ∑ U ∈ filtCuts, paritySign (∑ v ∈ U, c v) * ∏ e ∈ cutEdges G U, σ e := by
    unfold cutFunctional
    simp_rw [fourierCoeff_rho]
    have hite : ∀ U ∈ smallCuts G d,
        paritySign (∑ v ∈ U, c v) * (if cutEdges G U ⊆ F then ∏ e ∈ cutEdges G U, σ e else 0) =
          if cutEdges G U ⊆ F then paritySign (∑ v ∈ U, c v) * ∏ e ∈ cutEdges G U, σ e else 0 := by
      intro U _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hite, ← Finset.sum_filter]
  have hbij :
      ∑ U ∈ filtCuts, paritySign (∑ v ∈ U, c v) * ∏ e ∈ cutEdges G U, σ e =
        ∑ I ∈ nonGiantComps.powerset,
          paritySign (∑ v ∈ unionComps I, c v) * ∏ e ∈ cutEdges G (unionComps I), σ e := by
    refine (Finset.sum_bij (fun I _ => unionComps I) ?_ ?_ ?_ ?_).symm
    · intro I hI
      rw [Finset.mem_powerset] at hI
      have hBI : B ∉ I := fun hmem => (Finset.mem_erase.mp (hI hmem)).1 rfl
      have hdisj : Disjoint (unionComps I) (compVerts B) := by
        rw [Finset.disjoint_left]
        intro v hvI hvB
        rw [mem_compVerts] at hvB
        rw [mem_unionComps, hvB] at hvI
        exact hBI hvI
      have hcard_le : (unionComps I).card + (compVerts B).card ≤ Fintype.card V := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_univ _
      have hcut_sub : cutEdges G (unionComps I) ⊆ F := cutEdges_unionComps_subset I
      have hcut_le : (cutEdges G (unionComps I)).card ≤ d :=
        (Finset.card_le_card hcut_sub).trans hF
      rw [Finset.mem_filter, mem_smallCuts]
      exact ⟨⟨by omega, hcut_le⟩, hcut_sub⟩
    · intro I₁ _ I₂ _ heq
      exact unionComps_injective heq
    · intro U hU
      rw [Finset.mem_filter, mem_smallCuts] at hU
      obtain ⟨I, rfl⟩ := exists_unionComps_of_cutEdges_subset hU.2
      refine ⟨I, Finset.mem_powerset.mpr ?_, rfl⟩
      intro C hC
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ C⟩
      intro hCB
      have hBC : compVerts B ⊆ unionComps I := by
        intro v hv
        rw [mem_compVerts] at hv
        rw [mem_unionComps, hv, ← hCB]
        exact hC
      have hcard_le : (compVerts B).card ≤ (unionComps I).card := Finset.card_le_card hBC
      omega
    · intro I _
      rfl
  have hprod_eq :
      ∑ I ∈ nonGiantComps.powerset,
          paritySign (∑ v ∈ unionComps I, c v) * ∏ e ∈ cutEdges G (unionComps I), σ e =
        ∏ C ∈ nonGiantComps,
          (1 + paritySign (∑ v ∈ compVerts C, c v) * ∏ e ∈ cutEdges G (compVerts C), σ e) := by
    have hterm : ∀ I ∈ nonGiantComps.powerset,
        paritySign (∑ v ∈ unionComps I, c v) * ∏ e ∈ cutEdges G (unionComps I), σ e =
          ∏ C ∈ I, (paritySign (∑ v ∈ compVerts C, c v) * ∏ e ∈ cutEdges G (compVerts C), σ e) := by
      intro I _
      have hsum_c : ∑ v ∈ unionComps I, c v = ∑ C ∈ I, ∑ v ∈ compVerts C, c v := by
        unfold unionComps
        exact Finset.sum_biUnion fun C₁ _ C₂ _ hne => compVerts_disjoint hne
      rw [hsum_c, paritySign_sum, prod_cutEdges_unionComps I σ hσ, Finset.prod_mul_distrib]
    rw [Finset.sum_congr rfl hterm, Finset.prod_one_add]
  rw [hcf_eq, hbij, hprod_eq]
  refine Finset.prod_nonneg fun C _ => ?_
  let x : ℝ := paritySign (∑ v ∈ compVerts C, c v) * ∏ e ∈ cutEdges G (compVerts C), σ e
  have hxsq : x ^ 2 = 1 := by
    dsimp only [x]
    rw [mul_pow, paritySign_sq, one_mul, ← Finset.prod_pow]
    exact Finset.prod_eq_one fun e _ => hσ e
  change 0 ≤ 1 + x
  nlinarith

theorem abs_cutFunctional_rho_le :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 2) (d : ℕ)
      (F : Finset (Edge G)) (σ : Edge G → ℝ),
      1 ≤ Fintype.card V → (∀ e, |σ e| ≤ 1) →
      |cutFunctional G c d (rho F σ)| ≤ (2 : ℝ) ^ (p F - 1) := by
  intro G _ c d F σ hn hσ
  classical
  let filtCuts : Finset (Finset V) := (smallCuts G d).filter (fun U => cutEdges G U ⊆ F)
  have hcf_eq :
      cutFunctional G c d (rho F σ) =
        ∑ U ∈ filtCuts, paritySign (∑ v ∈ U, c v) * ∏ e ∈ cutEdges G U, σ e := by
    unfold cutFunctional
    simp_rw [fourierCoeff_rho]
    have hite : ∀ U ∈ smallCuts G d,
        paritySign (∑ v ∈ U, c v) * (if cutEdges G U ⊆ F then ∏ e ∈ cutEdges G U, σ e else 0) =
          if cutEdges G U ⊆ F then paritySign (∑ v ∈ U, c v) * ∏ e ∈ cutEdges G U, σ e else 0 := by
      intro U _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hite, ← Finset.sum_filter]
  have habs_le_card : |cutFunctional G c d (rho F σ)| ≤ (filtCuts.card : ℝ) := by
    rw [hcf_eq]
    calc
      |∑ U ∈ filtCuts, paritySign (∑ v ∈ U, c v) * ∏ e ∈ cutEdges G U, σ e|
        ≤ ∑ U ∈ filtCuts, |paritySign (∑ v ∈ U, c v) * ∏ e ∈ cutEdges G U, σ e| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _U ∈ filtCuts, (1 : ℝ) := by
          refine Finset.sum_le_sum fun U _ => ?_
          have hp_abs : |paritySign (∑ v ∈ U, c v)| = 1 := by
            have hsq := paritySign_sq (∑ v ∈ U, c v)
            nlinarith [sq_abs (paritySign (∑ v ∈ U, c v)), abs_nonneg (paritySign (∑ v ∈ U, c v))]
          rw [abs_mul, hp_abs, one_mul, Finset.abs_prod]
          exact Finset.prod_le_one₀ (fun e _ => abs_nonneg (σ e)) (fun e _ => hσ e)
      _ = (filtCuts.card : ℝ) := by simp
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hne
  let C₀ : (delGraph G F).ConnectedComponent := (delGraph G F).connectedComponentMk v₀
  let toSub : Finset V → Finset (delGraph G F).ConnectedComponent := fun U =>
    let I := Finset.univ.filter (fun C => compVerts C ⊆ U)
    if C₀ ∈ I then Iᶜ else I
  have hcard_nat : filtCuts.card ≤ 2 ^ (p F - 1) := by
    have hinj : Set.InjOn toSub (filtCuts : Set (Finset V)) := by
      intro U₁ hU₁ U₂ hU₂ heq
      rw [Finset.mem_coe, Finset.mem_filter, mem_smallCuts] at hU₁ hU₂
      have hU1_eq :
          U₁ = unionComps (Finset.univ.filter (fun C : (delGraph G F).ConnectedComponent => compVerts C ⊆ U₁)) := by
        ext v
        simp only [mem_unionComps, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hv w hw
          rw [mem_compVerts] at hw
          have hr : (delGraph G F).Reachable v w :=
            SimpleGraph.ConnectedComponent.exact hw.symm
          exact hr.elim fun q => walk_mem_of_delGraph hU₁.2 q hv
        · intro hsub
          exact hsub ((mem_compVerts _ v).mpr rfl)
      have hU2_eq :
          U₂ = unionComps (Finset.univ.filter (fun C : (delGraph G F).ConnectedComponent => compVerts C ⊆ U₂)) := by
        ext v
        simp only [mem_unionComps, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hv w hw
          rw [mem_compVerts] at hw
          have hr : (delGraph G F).Reachable v w :=
            SimpleGraph.ConnectedComponent.exact hw.symm
          exact hr.elim fun q => walk_mem_of_delGraph hU₂.2 q hv
        · intro hsub
          exact hsub ((mem_compVerts _ v).mpr rfl)
      have h1_cases : unionComps (toSub U₁) = U₁ ∨ unionComps (toSub U₁) = U₁ᶜ := by
        dsimp only [toSub]
        split_ifs
        · right; rw [unionComps_compl, ← hU1_eq]
        · left; exact hU1_eq.symm
      have h2_cases : unionComps (toSub U₂) = U₂ ∨ unionComps (toSub U₂) = U₂ᶜ := by
        dsimp only [toSub]
        split_ifs
        · right; rw [unionComps_compl, ← hU2_eq]
        · left; exact hU2_eq.symm
      have hueq : unionComps (toSub U₁) = unionComps (toSub U₂) := by rw [heq]
      rcases h1_cases with h1 | h1 <;> rcases h2_cases with h2 | h2
      · exact h1.symm.trans (hueq.trans h2)
      · exfalso
        have hcomp : U₁ = U₂ᶜ := h1.symm.trans (hueq.trans h2)
        have hc1 := hU₁.1.1
        have hc2 := hU₂.1.1
        have hcc : U₁.card = Fintype.card V - U₂.card := by rw [hcomp, Finset.card_compl]
        have hle : U₂.card ≤ Fintype.card V := Finset.card_le_univ U₂
        omega
      · exfalso
        have hcomp : U₁ᶜ = U₂ := h1.symm.trans (hueq.trans h2)
        have hc1 := hU₁.1.1
        have hc2 := hU₂.1.1
        have hcc : U₂.card = Fintype.card V - U₁.card := by rw [← hcomp, Finset.card_compl]
        have hle : U₁.card ≤ Fintype.card V := Finset.card_le_univ U₁
        omega
      · have hcomp : U₁ᶜ = U₂ᶜ := h1.symm.trans (hueq.trans h2)
        exact compl_injective hcomp
    have himg : ∀ U ∈ filtCuts, toSub U ∈ ((Finset.univ : Finset (delGraph G F).ConnectedComponent).erase C₀).powerset := by
      intro U _
      rw [Finset.mem_powerset]
      intro C hC
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ C⟩
      intro hCC0
      rw [hCC0] at hC
      dsimp only [toSub] at hC
      split_ifs at hC with hC0
      · exact (Finset.mem_compl.mp hC) hC0
      · exact hC0 hC
    calc
      filtCuts.card ≤ ((Finset.univ : Finset (delGraph G F).ConnectedComponent).erase C₀).powerset.card :=
        Finset.card_le_card_of_injOn toSub himg hinj
      _ = 2 ^ ((Finset.univ : Finset (delGraph G F).ConnectedComponent).erase C₀).card :=
        Finset.card_powerset _
      _ = 2 ^ (p F - 1) := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ C₀), Finset.card_univ]
        rfl
  calc
    |cutFunctional G c d (rho F σ)| ≤ (filtCuts.card : ℝ) := habs_le_card
    _ ≤ ((2 ^ (p F - 1) : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    _ = (2 : ℝ) ^ (p F - 1) := by push_cast; rfl

theorem k_mul_p_sub_one_le :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (F : Finset (Edge G)),
      IsKEdgeConnected G k → k * (p F - 1) ≤ 2 * F.card := by
  intro G _ k F hkconn
  by_cases hp1 : p F ≤ 1
  · have hz : p F - 1 = 0 := by omega
    rw [hz, mul_zero]
    exact Nat.zero_le _
  · have hp2 : 2 ≤ p F := by omega
    have hcomp_cut : ∀ C : (delGraph G F).ConnectedComponent, k ≤ (cutEdges G (compVerts C)).card := by
      intro C
      have hpos : 0 < (compVerts C).card := (compVerts_nonempty C).card_pos
      have hex : ∃ C' : (delGraph G F).ConnectedComponent, C' ≠ C := by
        have hcard : 0 < ((Finset.univ : Finset (delGraph G F).ConnectedComponent).erase C).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ C), Finset.card_univ]
          change 0 < p F - 1
          omega
        obtain ⟨C', hC'⟩ := Finset.card_pos.mp hcard
        exact ⟨C', (Finset.mem_erase.mp hC').1⟩
      obtain ⟨C', hne⟩ := hex
      have hpos' : 0 < (compVerts C').card := (compVerts_nonempty C').card_pos
      have hle : (compVerts C).card + (compVerts C').card ≤ Fintype.card V := by
        rw [← Finset.card_union_of_disjoint (compVerts_disjoint hne.symm)]
        exact Finset.card_le_univ _
      exact hkconn (compVerts C) hpos (by omega)
    have hsum : k * p F ≤ 2 * F.card := by
      calc
        k * p F = ∑ _C : (delGraph G F).ConnectedComponent, k := by
          simp [p, mul_comm]
        _ ≤ ∑ C : (delGraph G F).ConnectedComponent, (cutEdges G (compVerts C)).card :=
          Finset.sum_le_sum fun C _ => hcomp_cut C
        _ ≤ 2 * F.card := sum_card_cutEdges_compVerts_le G F
    exact (Nat.mul_le_mul_left k (Nat.sub_le (p F) 1)).trans hsum

end GraphDeletion

/-! ## Section 4: Theorem A1 — Tseitin Exponential AMC Lower Bound (`arXiv:2611.01055v1` §5 OP #3) -/

section TheoremA1

variable {V : Type*} [DecidableEq V] [Fintype V]

private lemma list_map_neg_mul_sum {α : Type*} (ts : List α) (f : α → ℝ) (r : ℝ) :
    -(ts.map f).sum * r = (ts.map (fun t => (-f t) * r)).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith

private lemma list_map_sum_le {α : Type*} (ts : List α) (g : α → ℝ) (M : ℝ)
    (hle : ∀ t ∈ ts, g t ≤ M) : (ts.map g).sum ≤ (ts.length : ℝ) * M := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have ht : g t ≤ M := hle t (List.mem_cons_self ..)
    have hts : (ts.map g).sum ≤ (ts.length : ℝ) * M :=
      ih fun u hu => hle u (List.mem_cons_of_mem t hu)
    linarith

theorem theorem_A1_tseitin_lb_nat_pow :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 2)
      (d k : ℕ) (h ε : ℝ) (D : NonnegProductDecomp (Edge G)),
      2 ≤ Fintype.card V →
      3 ≤ k →
      G.Connected →
      IsKEdgeConnected G k →
      (∀ v, G.degree v ≤ d) →
      0 < h →
      (∀ S : Finset V, 0 < S.card → 2 * S.card ≤ Fintype.card V →
        h * (S.card : ℝ) ≤ ((cutEdges G S).card : ℝ)) →
      2 * (d : ℝ) < h * (Fintype.card V : ℝ) →
      0 < ε →
      ε ≤ 1 →
      (∑ v : V, c v) = 1 →
      (∀ z : Edge G → Bool, D.eval z = tseitinShift G c ε z) →
      ε ^ k * (2 : ℝ) ^ ((k - 2) * (d + 1)) ≤
        ((D.terms.length : ℝ) * ((Fintype.card V : ℝ) - ε)) ^ k := by
  intro G _ c d k h ε D hn hk hconn hkconn hdeg hh hexp hdh hε_pos hε_le _hodd hD
  have hn4 : 4 ≤ Fintype.card V := card_ge_four_of_isKEdgeConnected G k hn hk hkconn
  let M : ℝ := (Fintype.card V : ℝ) - ε
  have hM_nonneg : 0 ≤ M := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    dsimp only [M]
    linarith
  have hD_le : ∀ z : Edge G → Bool, D.eval z ≤ M := fun z =>
    (hD z).symm ▸ tseitinShift_le G c ε z
  have hcf_D : cutFunctional G c d D.eval = -ε := by
    have hfun : D.eval = tseitinShift G c ε := funext hD
    rw [hfun]
    exact cutFunctional_tseitinShift G c d ε hconn hn4 hdeg
  let r : ℝ := ((2 : ℝ) ^ ((k - 2) * (d + 1))) ^ (1 / (k : ℝ))
  have hr_pos : 0 < r := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hr_pow : r ^ k = (2 : ℝ) ^ ((k - 2) * (d + 1)) := by
    dsimp only [r]
    rw [← Real.rpow_natCast (((2 : ℝ) ^ ((k - 2) * (d + 1))) ^ (1 / (k : ℝ))) k,
      ← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hk_ne, Real.rpow_one]
  have hterm_le : ∀ t ∈ D.terms, (-cutFunctional G c d t.eval) * r ≤ M := by
    intro t ht
    have ht_dom : t.eta * ∏ e : Edge G, (1 + |t.beta e|) ≤ M := modal_domination D M hD_le t ht
    let wt : Finset (Edge G) → ℝ := alphaWt (fun e => |t.beta e|)
    let σ : Edge G → ℝ := fun e => strictSign (t.beta e)
    have hwt_nonneg : ∀ F : Finset (Edge G), 0 ≤ wt F := fun F =>
      alphaWt_nonneg (fun e => |t.beta e|) F (fun e => abs_nonneg _) (fun e => t.beta_bound e)
    have hσ_sq : ∀ e : Edge G, σ e ^ 2 = 1 := fun e => strictSign_sq (t.beta e)
    have hσ_abs : ∀ e : Edge G, |σ e| ≤ 1 := fun e => by
      have hsq := hσ_sq e
      nlinarith [sq_abs (σ e), abs_nonneg (σ e)]
    have heval_eq :
        t.eval = fun z => t.eta * ∑ F : Finset (Edge G), wt F * rho F σ z := by
      funext z
      unfold NonnegProductTerm.eval
      rw [canonical_refinement]
    have hcf_t :
        cutFunctional G c d t.eval =
          t.eta * ∑ F : Finset (Edge G), wt F * cutFunctional G c d (rho F σ) := by
      rw [heval_eq, cutFunctional_smul, cutFunctional_sum]
      congr 1
      refine Finset.sum_congr rfl fun F _ => cutFunctional_smul G c d (wt F) (rho F σ)
    let F_le : Finset (Finset (Edge G)) := Finset.univ.filter (fun F => F.card ≤ d)
    let F_gt : Finset (Finset (Edge G)) := Finset.univ.filter (fun F => ¬ F.card ≤ d)
    have hsplit :
        (∑ F : Finset (Edge G), wt F * cutFunctional G c d (rho F σ)) =
          (∑ F ∈ F_le, wt F * cutFunctional G c d (rho F σ)) +
            (∑ F ∈ F_gt, wt F * cutFunctional G c d (rho F σ)) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun F : Finset (Edge G) => F.card ≤ d)
        (fun F => wt F * cutFunctional G c d (rho F σ))).symm
    have hle_nonneg : 0 ≤ ∑ F ∈ F_le, wt F * cutFunctional G c d (rho F σ) := by
      refine Finset.sum_nonneg fun F hF => ?_
      have hF_card : F.card ≤ d := (Finset.mem_filter.mp hF).2
      exact mul_nonneg (hwt_nonneg F)
        (cutFunctional_rho_nonneg_of_le G c d F σ h hF_card hh hexp hdh hσ_sq)
    have hneg_cf :
        -cutFunctional G c d t.eval ≤ t.eta * ∑ F ∈ F_gt, wt F * (2 : ℝ) ^ (p F - 1) := by
      calc
        -cutFunctional G c d t.eval
          = t.eta * (-∑ F : Finset (Edge G), wt F * cutFunctional G c d (rho F σ)) := by
              rw [hcf_t]; ring
        _ ≤ t.eta * (-∑ F ∈ F_gt, wt F * cutFunctional G c d (rho F σ)) :=
              mul_le_mul_of_nonneg_left (by linarith) t.eta_nonneg
        _ = t.eta * ∑ F ∈ F_gt, wt F * (-cutFunctional G c d (rho F σ)) := by
              rw [← Finset.sum_neg_distrib]
              congr 1
              exact Finset.sum_congr rfl fun F _ => by ring
        _ ≤ t.eta * ∑ F ∈ F_gt, wt F * (2 : ℝ) ^ (p F - 1) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun F _ => ?_) t.eta_nonneg
              refine mul_le_mul_of_nonneg_left ?_ (hwt_nonneg F)
              exact (neg_le_abs _).trans
                (abs_cutFunctional_rho_le G c d F σ (by omega) hσ_abs)
    have hgt_pow : ∀ F ∈ F_gt, (2 : ℝ) ^ (p F - 1) * r ≤ (2 : ℝ) ^ F.card := by
      intro F hF
      have hFgt : d + 1 ≤ F.card := by
        have := (Finset.mem_filter.mp hF).2
        omega
      have hexp_k : k * (p F - 1) + (k - 2) * (d + 1) ≤ k * F.card := by
        have hk1 : k * (p F - 1) ≤ 2 * F.card := k_mul_p_sub_one_le G k F hkconn
        have hk2 : (k - 2) * (d + 1) ≤ (k - 2) * F.card := Nat.mul_le_mul_left (k - 2) hFgt
        have hadd : 2 * F.card + (k - 2) * F.card = k * F.card := by
          rw [← add_mul, Nat.add_sub_of_le (by omega)]
        omega
      have hpow_le : ((2 : ℝ) ^ (p F - 1) * r) ^ k ≤ ((2 : ℝ) ^ F.card) ^ k := by
        rw [mul_pow, hr_pow, ← pow_mul, ← pow_add, ← pow_mul, mul_comm (p F - 1) k, mul_comm F.card k]
        exact pow_le_pow_right₀ (by norm_num) hexp_k
      exact le_of_pow_le_pow_left₀ (by omega) (by positivity) hpow_le
    calc
      (-cutFunctional G c d t.eval) * r
        ≤ (t.eta * ∑ F ∈ F_gt, wt F * (2 : ℝ) ^ (p F - 1)) * r :=
            mul_le_mul_of_nonneg_right hneg_cf hr_pos.le
      _ = t.eta * ∑ F ∈ F_gt, wt F * ((2 : ℝ) ^ (p F - 1) * r) := by
            rw [mul_assoc, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun F _ => by ring
      _ ≤ t.eta * ∑ F ∈ F_gt, wt F * (2 : ℝ) ^ F.card := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun F hF => ?_) t.eta_nonneg
            exact mul_le_mul_of_nonneg_left (hgt_pow F hF) (hwt_nonneg F)
      _ ≤ t.eta * ∑ F : Finset (Edge G), wt F * (2 : ℝ) ^ F.card := by
            refine mul_le_mul_of_nonneg_left ?_ t.eta_nonneg
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun F _ _ => mul_nonneg (hwt_nonneg F) (by positivity)
      _ = t.eta * ∏ e : Edge G, (1 + |t.beta e|) := by
            rw [sum_alphaWt_mul_two_pow]
      _ ≤ M := ht_dom
  have hsum_le : ε * r ≤ (D.terms.length : ℝ) * M := by
    have hD_cf : -(D.terms.map (fun t => cutFunctional G c d t.eval)).sum = ε := by
      have hev : (fun z => (D.terms.map (fun t => t.eval z)).sum) = D.eval := rfl
      rw [← cutFunctional_list_sum G c d D.terms, hev, hcf_D]
      ring
    calc
      ε * r = -(D.terms.map (fun t => cutFunctional G c d t.eval)).sum * r := by rw [hD_cf]
      _ = (D.terms.map (fun t => (-cutFunctional G c d t.eval) * r)).sum :=
            list_map_neg_mul_sum D.terms (fun t => cutFunctional G c d t.eval) r
      _ ≤ (D.terms.length : ℝ) * M := list_map_sum_le D.terms _ M hterm_le
  have hpow : (ε * r) ^ k ≤ ((D.terms.length : ℝ) * M) ^ k :=
    pow_le_pow_left₀ (mul_nonneg hε_pos.le hr_pos.le) hsum_le k
  calc
    ε ^ k * (2 : ℝ) ^ ((k - 2) * (d + 1)) = (ε * r) ^ k := by
      rw [mul_pow, hr_pow]
    _ ≤ ((D.terms.length : ℝ) * M) ^ k := hpow

theorem theorem_A1_tseitin_lb :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 2)
      (d k : ℕ) (h ε : ℝ) (D : NonnegProductDecomp (Edge G)),
      2 ≤ Fintype.card V →
      3 ≤ k →
      G.Connected →
      IsKEdgeConnected G k →
      (∀ v, G.degree v ≤ d) →
      0 < h →
      (∀ S : Finset V, 0 < S.card → 2 * S.card ≤ Fintype.card V →
        h * (S.card : ℝ) ≤ ((cutEdges G S).card : ℝ)) →
      2 * (d : ℝ) < h * (Fintype.card V : ℝ) →
      0 < ε →
      ε ≤ 1 →
      (∑ v : V, c v) = 1 →
      (∀ z : Edge G → Bool, D.eval z = tseitinShift G c ε z) →
      ε / ((Fintype.card V : ℝ) - ε) * (2 : ℝ) ^ ((1 - 2 / (k : ℝ)) * ((d + 1 : ℕ) : ℝ)) ≤
        (D.terms.length : ℝ) := by
  intro G _ c d k h ε D hn hk hconn hkconn hdeg hh hexp hdh hε_pos hε_le hodd hD
  have hnat := theorem_A1_tseitin_lb_nat_pow G c d k h ε D hn hk hconn hkconn hdeg hh hexp hdh
    hε_pos hε_le hodd hD
  have hM_pos : 0 < (Fintype.card V : ℝ) - ε := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hrpow := Real.rpow_le_rpow (by positivity) hnat (by positivity : 0 ≤ 1 / (k : ℝ))
  have hlhs :
      (ε ^ k * (2 : ℝ) ^ ((k - 2) * (d + 1))) ^ (1 / (k : ℝ)) =
        ε * (2 : ℝ) ^ ((1 - 2 / (k : ℝ)) * ((d + 1 : ℕ) : ℝ)) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ε k,
      ← Real.rpow_natCast (2 : ℝ) ((k - 2) * (d + 1)), ← Real.rpow_mul hε_pos.le,
      ← Real.rpow_mul (by norm_num), one_div, mul_inv_cancel₀ hk_ne, Real.rpow_one]
    congr 2
    have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [Nat.cast_mul, hk2]
    field_simp
  have hrhs :
      (((D.terms.length : ℝ) * ((Fintype.card V : ℝ) - ε)) ^ k) ^ (1 / (k : ℝ)) =
        (D.terms.length : ℝ) * ((Fintype.card V : ℝ) - ε) := by
    rw [← Real.rpow_natCast ((D.terms.length : ℝ) * ((Fintype.card V : ℝ) - ε)) k,
      ← Real.rpow_mul (mul_nonneg (Nat.cast_nonneg _) hM_pos.le),
      one_div, mul_inv_cancel₀ hk_ne, Real.rpow_one]
  rw [hlhs, hrhs] at hrpow
  rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
  exact hrpow

end TheoremA1

/-! ## Section 5: Exact Edge Expansion, Girth, and Edge-Connectivity (`arXiv:2611.01055v1` §3.4 Thm 3.24) -/

/-- Exact edge expansion constant `h`: sharp minimum cut ratio over vertex subsets of size at most `|V| / 2`. -/
def IsExactEdgeExpansion {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℝ) : Prop :=
  0 < h ∧
    (∀ S : Finset V, 0 < S.card → 2 * S.card ≤ Fintype.card V →
      h * (S.card : ℝ) ≤ ((cutEdges G S).card : ℝ)) ∧
    (∀ c : ℝ, (∀ S : Finset V, 0 < S.card → 2 * S.card ≤ Fintype.card V →
      c * (S.card : ℝ) ≤ ((cutEdges G S).card : ℝ)) → c ≤ h)

section GirthExpansion

variable {V : Type*} [DecidableEq V] [Fintype V]

omit [DecidableEq V] [Fintype V] in
private lemma fintype_card_set_coe (S : Finset V) [Fintype ↥(S : Set V)] :
    Fintype.card ↥(S : Set V) = S.card := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private lemma cutEdges_card_add_twice_induce_ncard
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (cutEdges G S).card + 2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ v ∈ S, G.degree v := by
  classical
  let H := G.induce (S : Set V)
  have hncard : H.edgeFinset.card = H.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  have hcut :
      (cutEdges G S).card = ∑ v ∈ S, ((G.neighborFinset v).filter (· ∉ S)).card := by
    let D := S.sigma (fun v => (G.neighborFinset v).filter (· ∉ S))
    have hD_card : D.card = ∑ v ∈ S, ((G.neighborFinset v).filter (· ∉ S)).card := by
      simp only [D, Finset.card_sigma]
    rw [← hD_card]
    refine Eq.symm (Finset.card_bij
      (fun p hp => by
        have hp' := Finset.mem_sigma.mp hp
        have hadj : G.Adj p.1 p.2 := (G.mem_neighborFinset p.1 p.2).mp (Finset.mem_filter.mp hp'.2).1
        exact (⟨s(p.1, p.2), G.mem_edgeFinset.mpr hadj⟩ : Edge G))
      ?_ ?_ ?_)
    · intro p hp
      have hp' := Finset.mem_sigma.mp hp
      have h1 : p.1 ∈ S := hp'.1
      have h2 : p.2 ∉ S := (Finset.mem_filter.mp hp'.2).2
      rw [mem_cutEdges, crosses_mk]
      simp [h1, h2]
    · rintro ⟨v₁, w₁⟩ hp₁ ⟨v₂, w₂⟩ hp₂ hEq
      have hp₁' := Finset.mem_sigma.mp hp₁
      have hp₂' := Finset.mem_sigma.mp hp₂
      have hv₁ : v₁ ∈ S := hp₁'.1
      have hw₁ : w₁ ∉ S := (Finset.mem_filter.mp hp₁'.2).2
      have hv₂ : v₂ ∈ S := hp₂'.1
      have hw₂ : w₂ ∉ S := (Finset.mem_filter.mp hp₂'.2).2
      have hs : s(v₁, w₁) = s(v₂, w₂) := congrArg Subtype.val hEq
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hv₁ hw₂
    · rintro ⟨e₀, he₀⟩ he
      induction e₀ using Sym2.ind with
      | _ u w =>
        have hadj : G.Adj u w := G.mem_edgeFinset.mp he₀
        rw [mem_cutEdges, crosses_mk] at he
        by_cases hu : u ∈ S <;> by_cases hw : w ∈ S
        · simp [hu, hw] at he
        · refine ⟨⟨u, w⟩, Finset.mem_sigma.mpr ⟨hu, Finset.mem_filter.mpr ⟨?_, hw⟩⟩, rfl⟩
          exact (G.mem_neighborFinset u w).mpr hadj
        · refine ⟨⟨w, u⟩, Finset.mem_sigma.mpr ⟨hw, Finset.mem_filter.mpr ⟨?_, hu⟩⟩, ?_⟩
          · exact (G.mem_neighborFinset w u).mpr hadj.symm
          · exact Subtype.ext (Sym2.eq_swap)
        · simp [hu, hw] at he
  have hind :
      2 * H.edgeFinset.card = ∑ v ∈ S, ((G.neighborFinset v).filter (· ∈ S)).card := by
    rw [← H.sum_degrees_eq_twice_card_edges]
    have hdeg_eq : ∀ u : ↥(S : Set V), H.degree u = ((G.neighborFinset u.1).filter (· ∈ S)).card := by
      intro u
      rw [← H.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u.1 w.1).mpr hw, w.2⟩
      · intro w₁ _ w₂ _ hEq
        exact Subtype.ext hEq
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxN, hxS⟩
        refine ⟨⟨x, hxS⟩, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact (G.mem_neighborFinset u.1 x).mp hxN
    simp_rw [hdeg_eq]
    exact Finset.sum_coe_sort S (fun v => ((G.neighborFinset v).filter (· ∈ S)).card)
  rw [← hncard, hcut, hind, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [add_comm, Finset.card_filter_add_card_filter_not, G.card_neighborFinset_eq_degree]

omit [Fintype V] in
private lemma two_mul_induce_ncard_le (G : SimpleGraph V) (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard ≤ S.card * (S.card - 1) := by
  classical
  let H := G.induce (S : Set V)
  have hncard : H.edgeFinset.card = H.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  rw [← hncard, ← H.sum_degrees_eq_twice_card_edges]
  have hdeg : ∀ u : ↥(S : Set V), H.degree u ≤ S.card - 1 := by
    intro u
    rw [← H.card_neighborFinset_eq_degree]
    have hsub : H.neighborFinset u ⊆ Finset.univ.erase u := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      rw [Finset.mem_erase]
      exact ⟨(H.ne_of_adj hw).symm, Finset.mem_univ w⟩
    calc
      (H.neighborFinset u).card ≤ (Finset.univ.erase u).card := Finset.card_le_card hsub
      _ = Fintype.card ↥(S : Set V) - 1 := Finset.card_erase_of_mem (Finset.mem_univ u)
      _ = S.card - 1 := by rw [fintype_card_set_coe]
  calc
    ∑ u : ↥(S : Set V), H.degree u ≤ ∑ _u : ↥(S : Set V), (S.card - 1) :=
      Finset.sum_le_sum fun u _ => hdeg u
    _ = Fintype.card ↥(S : Set V) * (S.card - 1) := by simp
    _ = S.card * (S.card - 1) := by rw [fintype_card_set_coe]

omit [DecidableEq V] [Fintype V] in
private lemma induce_isAcyclic_of_lt_girth
    (G : SimpleGraph V) (g : ℕ)
    (hg : ∀ (v : V) (p : G.Walk v v), p.IsCycle → g ≤ p.length)
    {S : Finset V} (hS : S.card < g) :
    (G.induce (S : Set V)).IsAcyclic := by
  intro u p hp
  let f : G.induce (S : Set V) →g G := ⟨Subtype.val, fun h => h⟩
  have hcyc : (p.map f).IsCycle := hp.map Subtype.val_injective
  have hge : g ≤ (p.map f).length := hg u.1 (p.map f) hcyc
  rw [SimpleGraph.Walk.length_map] at hge
  have hlt : p.tail.length < Fintype.card ↥(S : Set V) := hp.isPath_tail.length_lt
  have hlen : p.tail.length + 1 = p.length := p.length_tail_add_one hp.not_nil
  rw [fintype_card_set_coe] at hlt
  omega

theorem edge_connected_of_girth_expansion :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (d_G g : ℕ) (h : ℝ),
      2 ≤ Fintype.card V →
      3 ≤ d_G →
      (∀ v : V, G.degree v = d_G) →
      3 ≤ g →
      (∀ (v : V) (p : G.Walk v v), p.IsCycle → g ≤ p.length) →
      G.Connected →
      0 < h →
      (∀ S : Finset V, 0 < S.card → 2 * S.card ≤ Fintype.card V →
        h * (S.card : ℝ) ≤ ((cutEdges G S).card : ℝ)) →
      4 < h * (g : ℝ) →
      IsKEdgeConnected G (min d_G (Nat.ceil (h * (g : ℝ)))) ∧
        3 ≤ min d_G (Nat.ceil (h * (g : ℝ))) := by
  intro G _ d_G g h _hn hd_G hreg hg_ge hg _hconn hh hexp hhg
  have hceil_ge5 : 5 ≤ Nat.ceil (h * (g : ℝ)) := by
    exact Nat.add_one_le_ceil_iff.mpr (by exact_mod_cast hhg)
  have hk_ge3 : 3 ≤ min d_G (Nat.ceil (h * (g : ℝ))) := le_min hd_G (by omega)
  refine ⟨?_, hk_ge3⟩
  have hhalf : ∀ S : Finset V, 0 < S.card → 2 * S.card ≤ Fintype.card V →
      min d_G (Nat.ceil (h * (g : ℝ))) ≤ (cutEdges G S).card := by
    intro S hS_pos hS_half
    by_cases hSg : S.card < g
    · have hacyc : (G.induce (S : Set V)).IsAcyclic := induce_isAcyclic_of_lt_girth G g hg hSg
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hS_pos
      have : Nonempty ↥(S : Set V) := ⟨⟨v₀, hv₀⟩⟩
      have hnc : (G.induce (S : Set V)).edgeSet.ncard + 1 ≤ Nat.card ↥(S : Set V) :=
        hacyc.ncard_edgeSet_add_one_le_card
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at hnc
      have hbal := cutEdges_card_add_twice_induce_ncard G S
      have hsum : ∑ v ∈ S, G.degree v = d_G * S.card := by
        calc
          ∑ v ∈ S, G.degree v = ∑ _v ∈ S, d_G := Finset.sum_congr rfl fun v _ => hreg v
          _ = d_G * S.card := by simp [mul_comm]
      rw [hsum] at hbal
      have hd_cut : d_G ≤ (cutEdges G S).card := by
        have h1 : d_G * 1 + 2 * S.card ≤ d_G * S.card + 2 := by
          have hmul : (d_G - 2) * 1 ≤ (d_G - 2) * S.card := Nat.mul_le_mul_left (d_G - 2) hS_pos
          zify [show 2 ≤ d_G by omega] at hmul ⊢
          nlinarith
        omega
      exact (min_le_left _ _).trans hd_cut
    · have hgS : (g : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (by omega : g ≤ S.card)
      have hcut_real : h * (g : ℝ) ≤ ((cutEdges G S).card : ℝ) :=
        (mul_le_mul_of_nonneg_left hgS hh.le).trans (hexp S hS_pos hS_half)
      have hceil_le : Nat.ceil (h * (g : ℝ)) ≤ (cutEdges G S).card := Nat.ceil_le.mpr hcut_real
      exact (min_le_right _ _).trans hceil_le
  intro S hS_pos hS_lt
  by_cases hS_half : 2 * S.card ≤ Fintype.card V
  · exact hhalf S hS_pos hS_half
  · have hc_pos : 0 < Sᶜ.card := by
      rw [Finset.card_compl]
      omega
    have hc_half : 2 * Sᶜ.card ≤ Fintype.card V := by
      rw [Finset.card_compl]
      omega
    rw [← cutEdges_compl G S]
    exact hhalf Sᶜ hc_pos hc_half

end GirthExpansion

/-! ## Section 6: Minimum Graph Size `2 * d_G < h * |V|` & Corollary A1.1 (`arXiv:2611.01055v1` §3.4 Thm 3.24) -/

section CorollaryA1_1

variable {V : Type*} [DecidableEq V] [Fintype V]

private lemma card_ge_deg_add_one
    (G : SimpleGraph V) [DecidableRel G.Adj] (d_G : ℕ)
    (hn : 1 ≤ Fintype.card V) (hreg : ∀ v : V, G.degree v = d_G) :
    d_G + 1 ≤ Fintype.card V := by
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hn
  have hsub : G.neighborFinset v₀ ⊆ Finset.univ.erase v₀ := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw).symm, Finset.mem_univ w⟩
  have hle : (G.neighborFinset v₀).card ≤ (Finset.univ.erase v₀).card := Finset.card_le_card hsub
  rw [G.card_neighborFinset_eq_degree, hreg v₀, Finset.card_erase_of_mem (Finset.mem_univ v₀),
    Finset.card_univ] at hle
  omega

private lemma two_mul_deg_le_card_of_girth_ge_four
    (G : SimpleGraph V) [DecidableRel G.Adj] (d_G g : ℕ)
    (hn : 2 ≤ Fintype.card V) (hd_G : 3 ≤ d_G) (hreg : ∀ v : V, G.degree v = d_G)
    (hg4 : 4 ≤ g) (hg : ∀ (v : V) (p : G.Walk v v), p.IsCycle → g ≤ p.length) :
    2 * d_G ≤ Fintype.card V := by
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hne_nbr : (G.neighborFinset v₀).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hc : (G.neighborFinset v₀).card = 0 := by rw [hemp]; rfl
    rw [G.card_neighborFinset_eq_degree, hreg v₀] at hc
    omega
  obtain ⟨u₀, hu₀⟩ := hne_nbr
  have hadj0 : G.Adj v₀ u₀ := (G.mem_neighborFinset v₀ u₀).mp hu₀
  have hdisj : Disjoint (G.neighborFinset v₀) (G.neighborFinset u₀) := by
    rw [Finset.disjoint_left]
    intro w hwv hwu
    have hvw : G.Adj v₀ w := (G.mem_neighborFinset v₀ w).mp hwv
    have huw : G.Adj u₀ w := (G.mem_neighborFinset u₀ w).mp hwu
    have hvu_ne : v₀ ≠ u₀ := G.ne_of_adj hadj0
    have hvw_ne : v₀ ≠ w := G.ne_of_adj hvw
    have huw_ne : u₀ ≠ w := G.ne_of_adj huw
    let q : G.Walk u₀ v₀ := SimpleGraph.Walk.cons huw (SimpleGraph.Walk.cons hvw.symm .nil)
    let p : G.Walk v₀ v₀ := SimpleGraph.Walk.cons hadj0 q
    have hq_path : q.IsPath := by
      simp [q, SimpleGraph.Walk.isPath_def, huw_ne, hvu_ne.symm, hvw_ne.symm]
    have hed : s(v₀, u₀) ∉ q.edges := by
      simp [q, hvu_ne, hvw_ne, huw_ne]
    have hp_cyc : p.IsCycle := (SimpleGraph.Walk.cons_isCycle_iff q hadj0).mpr ⟨hq_path, hed⟩
    have hlen : g ≤ p.length := hg v₀ p hp_cyc
    have hplen : p.length = 3 := by simp [p, q]
    omega
  have hcard_union : (G.neighborFinset v₀ ∪ G.neighborFinset u₀).card = 2 * d_G := by
    rw [Finset.card_union_of_disjoint hdisj, G.card_neighborFinset_eq_degree,
      G.card_neighborFinset_eq_degree, hreg v₀, hreg u₀]
    omega
  calc
    2 * d_G = (G.neighborFinset v₀ ∪ G.neighborFinset u₀).card := hcard_union.symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

private lemma one_add_sum_range_two_pow (t : ℕ) :
    1 + ∑ j ∈ Finset.range t, (2 : ℕ) ^ j = 2 ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma two_mul_add_four_le_two_pow_succ (t : ℕ) (ht : 2 ≤ t) :
    2 * t + 4 ≤ 2 ^ (t + 1) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht2 : t = 1
    · subst ht2; norm_num
    · have hih := ih (by omega)
      rw [pow_succ]
      omega

private lemma bfs_card_ge_of_girth
    (G : SimpleGraph V) [DecidableRel G.Adj] (d_G g t : ℕ)
    (hn : 2 ≤ Fintype.card V) (hd_G : 3 ≤ d_G) (hreg : ∀ v : V, G.degree v = d_G)
    (hg : ∀ (v : V) (p : G.Walk v v), p.IsCycle → g ≤ p.length)
    (hconn : G.Connected) (htg : 2 * t < g) :
    1 + d_G * (2 ^ t - 1) ≤ Fintype.card V := by
  classical
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  let sphere : ℕ → Finset V := fun k => Finset.univ.filter (fun u => G.dist v₀ u = k)
  have hs0 : (sphere 0).card = 1 := by
    have heq : sphere 0 = {v₀} := by
      ext u
      simp only [sphere, Finset.mem_filter, Finset.mem_univ, true_and, hconn.dist_eq_zero_iff,
        Finset.mem_singleton]
      exact eq_comm
    rw [heq, Finset.card_singleton]
  have hs1 : (sphere 1).card = d_G := by
    have heq : sphere 1 = G.neighborFinset v₀ := by
      ext u
      simp [sphere, SimpleGraph.dist_eq_one_iff_adj, G.mem_neighborFinset]
    rw [heq, G.card_neighborFinset_eq_degree, hreg v₀]
  have hstep : ∀ k : ℕ, 1 ≤ k → k + 1 ≤ t →
      (d_G - 1) * (sphere k).card ≤ (sphere (k + 1)).card := by
    intro k hk1 hkt
    let child : V → Finset V := fun u => (G.neighborFinset u).filter (fun w => G.dist v₀ w = k + 1)
    have hchild_ge : ∀ u ∈ sphere k, d_G - 1 ≤ (child u).card := by
      intro u hu
      have hu_dist : G.dist v₀ u = k := (Finset.mem_filter.mp hu).2
      have hne_same : ∀ w ∈ G.neighborFinset u, G.dist v₀ w ≠ k := by
        intro w hw hdw
        have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
        obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist v₀ u
        obtain ⟨q, hq_path, hq_len⟩ := hconn.exists_path_of_dist v₀ w
        have hw_not : w ∉ p.support := by
          intro hw_supp
          have hlt := p.length_takeUntil_lt_length hw_supp hadj.ne.symm
          have hle := SimpleGraph.dist_le (p.takeUntil w hw_supp)
          omega
        have hp'_path : (p.concat hadj).IsPath := hp_path.concat hw_not hadj
        have hp'_len : (p.concat hadj).length = k + 1 := by simp [hp_len, hu_dist]
        have hp'_ne : p.concat hadj ≠ q := by
          intro hEq
          have := congrArg SimpleGraph.Walk.length hEq
          omega
        obtain ⟨z, _, _, c, hc_cyc, hc_len⟩ :=
          SimpleGraph.Walk.IsPath.exists_isCycle_length_le_add_of_ne hp'_path hq_path hp'_ne
        have hgc := hg z c hc_cyc
        omega
      have hprev_sub : ∀ w₁ w₂, w₁ ∈ G.neighborFinset u → G.dist v₀ w₁ = k - 1 →
          w₂ ∈ G.neighborFinset u → G.dist v₀ w₂ = k - 1 → w₁ = w₂ := by
        intro w₁ w₂ hw₁ hdw₁ hw₂ hdw₂
        by_contra hne
        have hadj1 : G.Adj u w₁ := (G.mem_neighborFinset u w₁).mp hw₁
        have hadj2 : G.Adj u w₂ := (G.mem_neighborFinset u w₂).mp hw₂
        obtain ⟨q₁, hq₁_path, hq₁_len⟩ := hconn.exists_path_of_dist v₀ w₁
        obtain ⟨q₂, hq₂_path, hq₂_len⟩ := hconn.exists_path_of_dist v₀ w₂
        have hu1 : u ∉ q₁.support := by
          intro hus
          have hle := SimpleGraph.dist_le (q₁.takeUntil u hus)
          have hle2 := q₁.length_takeUntil_le_length hus
          omega
        have hu2 : u ∉ q₂.support := by
          intro hus
          have hle := SimpleGraph.dist_le (q₂.takeUntil u hus)
          have hle2 := q₂.length_takeUntil_le_length hus
          omega
        let r₁ := q₁.concat hadj1.symm
        let r₂ := q₂.concat hadj2.symm
        have hr1_path : r₁.IsPath := hq₁_path.concat hu1 hadj1.symm
        have hr2_path : r₂.IsPath := hq₂_path.concat hu2 hadj2.symm
        have hr_ne : r₁ ≠ r₂ := by
          intro hEq
          have hrev : r₁.reverse = r₂.reverse := congrArg SimpleGraph.Walk.reverse hEq
          simp only [r₁, r₂, SimpleGraph.Walk.reverse_concat] at hrev
          have hsnd := congrArg SimpleGraph.Walk.snd hrev
          simp at hsnd
          exact hne hsnd
        obtain ⟨z, _, _, c, hc_cyc, hc_len⟩ :=
          SimpleGraph.Walk.IsPath.exists_isCycle_length_le_add_of_ne hr1_path hr2_path hr_ne
        have hgc := hg z c hc_cyc
        have hr1_len : r₁.length = k := by simp [r₁, hq₁_len]; omega
        have hr2_len : r₂.length = k := by simp [r₂, hq₂_len]; omega
        omega
      let prevSet : Finset V := (G.neighborFinset u).filter (fun w => G.dist v₀ w = k - 1)
      have hprev_le : prevSet.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ => ?_
        rcases Finset.mem_filter.mp hw₁ with ⟨hw₁N, hdw₁⟩
        rcases Finset.mem_filter.mp hw₂ with ⟨hw₂N, hdw₂⟩
        exact hprev_sub w₁ w₂ hw₁N hdw₁ hw₂N hdw₂
      have hcover : G.neighborFinset u ⊆ child u ∪ prevSet := by
        intro w hw
        have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
        have hdiff := hadj.diff_dist_adj (u := v₀)
        rw [hu_dist] at hdiff
        rcases hdiff with hsame | hnext | hprev
        · exact absurd hsame (hne_same w hw)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hnext⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, hprev⟩)
      have hdeg_le : d_G ≤ (child u).card + prevSet.card := by
        calc
          d_G = (G.neighborFinset u).card := by rw [G.card_neighborFinset_eq_degree, hreg u]
          _ ≤ (child u ∪ prevSet).card := Finset.card_le_card hcover
          _ ≤ (child u).card + prevSet.card := Finset.card_union_le _ _
      omega
    have hdisj : ∀ u₁ ∈ sphere k, ∀ u₂ ∈ sphere k, u₁ ≠ u₂ → Disjoint (child u₁) (child u₂) := by
      intro u₁ hu₁ u₂ hu₂ hne
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      have hu₁_dist : G.dist v₀ u₁ = k := (Finset.mem_filter.mp hu₁).2
      have hu₂_dist : G.dist v₀ u₂ = k := (Finset.mem_filter.mp hu₂).2
      rcases Finset.mem_filter.mp hw₁ with ⟨hw₁N, hw_dist⟩
      rcases Finset.mem_filter.mp hw₂ with ⟨hw₂N, _⟩
      have hadj1 : G.Adj u₁ w := (G.mem_neighborFinset u₁ w).mp hw₁N
      have hadj2 : G.Adj u₂ w := (G.mem_neighborFinset u₂ w).mp hw₂N
      obtain ⟨p₁, hp₁_path, hp₁_len⟩ := hconn.exists_path_of_dist v₀ u₁
      obtain ⟨p₂, hp₂_path, hp₂_len⟩ := hconn.exists_path_of_dist v₀ u₂
      have hw1 : w ∉ p₁.support := by
        intro hws
        have hle := SimpleGraph.dist_le (p₁.takeUntil w hws)
        have hle2 := p₁.length_takeUntil_le_length hws
        omega
      have hw2 : w ∉ p₂.support := by
        intro hws
        have hle := SimpleGraph.dist_le (p₂.takeUntil w hws)
        have hle2 := p₂.length_takeUntil_le_length hws
        omega
      let r₁ := p₁.concat hadj1
      let r₂ := p₂.concat hadj2
      have hr1_path : r₁.IsPath := hp₁_path.concat hw1 hadj1
      have hr2_path : r₂.IsPath := hp₂_path.concat hw2 hadj2
      have hr_ne : r₁ ≠ r₂ := by
        intro hEq
        have hrev : r₁.reverse = r₂.reverse := congrArg SimpleGraph.Walk.reverse hEq
        simp only [r₁, r₂, SimpleGraph.Walk.reverse_concat] at hrev
        have hsnd := congrArg SimpleGraph.Walk.snd hrev
        simp at hsnd
        exact hne hsnd
      obtain ⟨z, _, _, c, hc_cyc, hc_len⟩ :=
        SimpleGraph.Walk.IsPath.exists_isCycle_length_le_add_of_ne hr1_path hr2_path hr_ne
      have hgc := hg z c hc_cyc
      have hr1_len : r₁.length = k + 1 := by simp [r₁, hp₁_len, hu₁_dist]
      have hr2_len : r₂.length = k + 1 := by simp [r₂, hp₂_len, hu₂_dist]
      omega
    have hsub : (sphere k).biUnion child ⊆ sphere (k + 1) := by
      intro w hw
      rcases Finset.mem_biUnion.mp hw with ⟨u, _, hwu⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hwu).2⟩
    calc
      (d_G - 1) * (sphere k).card = ∑ _u ∈ sphere k, (d_G - 1) := by simp [mul_comm]
      _ ≤ ∑ u ∈ sphere k, (child u).card := Finset.sum_le_sum hchild_ge
      _ = ((sphere k).biUnion child).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (sphere (k + 1)).card := Finset.card_le_card hsub
  have hs_ge : ∀ k : ℕ, 1 ≤ k → k ≤ t → d_G * 2 ^ (k - 1) ≤ (sphere k).card := by
    intro k
    induction k with
    | zero => intro h0; omega
    | succ k ih =>
      intro _hk1 hkt
      by_cases hk0 : k = 0
      · subst hk0
        simpa using hs1.ge
      · have ihk := ih (by omega) (by omega)
        have hst := hstep k (by omega) hkt
        have h2 : 2 ≤ d_G - 1 := by omega
        have hmul : 2 * (d_G * 2 ^ (k - 1)) ≤ (d_G - 1) * (sphere k).card := by
          calc
            2 * (d_G * 2 ^ (k - 1)) ≤ (d_G - 1) * (d_G * 2 ^ (k - 1)) := Nat.mul_le_mul_right _ h2
            _ ≤ (d_G - 1) * (sphere k).card := Nat.mul_le_mul_left _ ihk
        have hpow : d_G * 2 ^ ((k + 1) - 1) = 2 * (d_G * 2 ^ (k - 1)) := by
          rw [Nat.add_sub_cancel]
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          ring
        omega
  have hs_disj : ∀ k₁ ∈ Finset.range (t + 1), ∀ k₂ ∈ Finset.range (t + 1),
      k₁ ≠ k₂ → Disjoint (sphere k₁) (sphere k₂) := by
    intro k₁ _ k₂ _ hne
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    have h1 := (Finset.mem_filter.mp hu₁).2
    have h2 := (Finset.mem_filter.mp hu₂).2
    exact hne (h1.symm.trans h2)
  have hsum_eq : ∑ k ∈ Finset.range (t + 1), (sphere k).card =
      ((Finset.range (t + 1)).biUnion sphere).card := (Finset.card_biUnion hs_disj).symm
  have hsum_range : ∑ k ∈ Finset.range (t + 1), (sphere k).card =
      (sphere 0).card + ∑ j ∈ Finset.range t, (sphere (j + 1)).card := by
    rw [Finset.sum_range_succ', add_comm]
  have hsum_lb : d_G * (2 ^ t - 1) ≤ ∑ j ∈ Finset.range t, (sphere (j + 1)).card := by
    calc
      d_G * (2 ^ t - 1) = d_G * ∑ j ∈ Finset.range t, (2 : ℕ) ^ j := by
        congr 1
        have h1 := one_add_sum_range_two_pow t
        omega
      _ = ∑ j ∈ Finset.range t, d_G * (2 : ℕ) ^ j := Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ Finset.range t, (sphere (j + 1)).card := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj_lt : j < t := Finset.mem_range.mp hj
        simpa using hs_ge (j + 1) (by omega) (by omega)
  calc
    1 + d_G * (2 ^ t - 1) ≤ (sphere 0).card + ∑ j ∈ Finset.range t, (sphere (j + 1)).card := by
      omega
    _ = ((Finset.range (t + 1)).biUnion sphere).card := by rw [← hsum_range, hsum_eq]
    _ ≤ Fintype.card V := Finset.card_le_univ _

theorem two_mul_deg_lt_h_mul_card :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (d_G g : ℕ) (h : ℝ),
      2 ≤ Fintype.card V →
      3 ≤ d_G →
      (∀ v : V, G.degree v = d_G) →
      3 ≤ g →
      (∀ (v : V) (p : G.Walk v v), p.IsCycle → g ≤ p.length) →
      G.Connected →
      IsExactEdgeExpansion G h →
      4 < h * (g : ℝ) →
      2 * (d_G : ℝ) < h * (Fintype.card V : ℝ) := by
  intro G _ d_G g h hn hd_G hreg hg_ge hg hconn hexp hhg
  have hlt4_or : g = 3 ∨ g = 4 ∨ 5 ≤ g := by omega
  rcases hlt4_or with rfl | rfl | hg5
  · -- Case g = 3
    by_cases h3d : 3 * d_G ≤ 2 * Fintype.card V
    · have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
      have hd_le : 3 * (d_G : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by exact_mod_cast h3d
      have h4h : (4 : ℝ) < h * 3 := by simpa using hhg
      nlinarith
    · have hn_ge_d1 : d_G + 1 ≤ Fintype.card V := card_ge_deg_add_one G d_G (by omega) hreg
      let c : ℝ := (d_G : ℝ) + 1 - (Fintype.card V : ℝ) / 2
      have hc_le_h : c ≤ h := by
        refine hexp.2.2 c fun S hS_pos hS_half => ?_
        have hbal := cutEdges_card_add_twice_induce_ncard G S
        have hsum : ∑ v ∈ S, G.degree v = d_G * S.card := by
          calc
            ∑ v ∈ S, G.degree v = ∑ _v ∈ S, d_G := Finset.sum_congr rfl fun v _ => hreg v
            _ = d_G * S.card := by simp [mul_comm]
        have hind := two_mul_induce_ncard_le G S
        rw [hsum] at hbal
        have hS_pos_real : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
        have hS_half_real : (S.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
          have : 2 * (S.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hS_half
          linarith
        have hbal_real : ((cutEdges G S).card : ℝ) + 2 * ((G.induce (S : Set V)).edgeSet.ncard : ℝ) =
            (d_G : ℝ) * (S.card : ℝ) := by exact_mod_cast hbal
        have hind_real : 2 * ((G.induce (S : Set V)).edgeSet.ncard : ℝ) ≤
            (S.card : ℝ) * ((S.card : ℝ) - 1) := by
          have h1 : 1 ≤ S.card := hS_pos
          have hcast : ((S.card * (S.card - 1) : ℕ) : ℝ) = (S.card : ℝ) * ((S.card : ℝ) - 1) := by
            rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one]
          rw [← hcast]
          exact_mod_cast hind
        dsimp only [c]
        nlinarith
      have hd_ge3 : (3 : ℝ) ≤ (d_G : ℝ) := by exact_mod_cast hd_G
      have hn_ge_real : (d_G : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn_ge_d1
      have hn_lt_real : 2 * (Fintype.card V : ℝ) < 3 * (d_G : ℝ) := by
        exact_mod_cast (by omega : 2 * Fintype.card V < 3 * d_G)
      have hid : 8 * (c * (Fintype.card V : ℝ) - 2 * (d_G : ℝ)) =
          2 * ((Fintype.card V : ℝ) - ((d_G : ℝ) + 1)) * (3 * (d_G : ℝ) - 2 * (Fintype.card V : ℝ)) +
            ((d_G : ℝ) - 2) * (3 * (d_G : ℝ) - 2 * (Fintype.card V : ℝ)) +
            (d_G : ℝ) * (3 * (d_G : ℝ) - 4) := by
        dsimp only [c]
        ring
      have hpos_cn : 2 * (d_G : ℝ) < c * (Fintype.card V : ℝ) := by nlinarith
      nlinarith
  · -- Case g = 4
    have h2d : 2 * d_G ≤ Fintype.card V :=
      two_mul_deg_le_card_of_girth_ge_four G d_G 4 hn hd_G hreg le_rfl hg
    have h1_lt_h : (1 : ℝ) < h := by
      have : (4 : ℝ) < h * 4 := by simpa using hhg
      linarith
    have h2d_real : 2 * (d_G : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h2d
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
    nlinarith
  · -- Case 5 ≤ g (covers g = 5, g = 6, and g ≥ 7 via BFS tree-ball up to radius t = (g - 1) / 2)
    let t : ℕ := (g - 1) / 2
    have ht_ge2 : 2 ≤ t := by dsimp [t]; omega
    have htg : 2 * t < g := by dsimp [t]; omega
    have hg_le_2t2 : g ≤ 2 * t + 2 := by dsimp [t]; omega
    have hbfs : 1 + d_G * (2 ^ t - 1) ≤ Fintype.card V :=
      bfs_card_ge_of_girth G d_G g t hn hd_G hreg hg hconn htg
    have hpow : 2 * t + 4 ≤ 2 ^ (t + 1) := two_mul_add_four_le_two_pow_succ t ht_ge2
    have htwo_mul_pow : 2 * t + 2 ≤ 2 * (2 ^ t - 1) := by
      have hp1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      rw [show 2 * (2 ^ t - 1) = 2 ^ (t + 1) - 2 by rw [pow_succ]; omega]
      omega
    have hgd_lt_2n : g * d_G < 2 * Fintype.card V := by
      calc
        g * d_G ≤ (2 * t + 2) * d_G := Nat.mul_le_mul_right d_G hg_le_2t2
        _ ≤ 2 * (2 ^ t - 1) * d_G := Nat.mul_le_mul_right d_G htwo_mul_pow
        _ = 2 * (d_G * (2 ^ t - 1)) := by ring
        _ < 2 * Fintype.card V := by omega
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
    have hgd_real : (g : ℝ) * (d_G : ℝ) < 2 * (Fintype.card V : ℝ) := by exact_mod_cast hgd_lt_2n
    have h1 : (g : ℝ) * (2 * (d_G : ℝ)) < 4 * (Fintype.card V : ℝ) := by linarith
    have h2 : 4 * (Fintype.card V : ℝ) < (h * (g : ℝ)) * (Fintype.card V : ℝ) :=
      mul_lt_mul_of_pos_right hhg hn_pos
    have h3 : (g : ℝ) * (2 * (d_G : ℝ)) < (g : ℝ) * (h * (Fintype.card V : ℝ)) := by linarith
    exact lt_of_mul_lt_mul_left h3 hg_pos.le

theorem corollary_A1_1_subsumes_part_thm324 :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 2)
      (d_G g : ℕ) (h ε : ℝ) (D : NonnegProductDecomp (Edge G)),
      2 ≤ Fintype.card V →
      3 ≤ d_G →
      (∀ v : V, G.degree v = d_G) →
      3 ≤ g →
      (∀ (v : V) (p : G.Walk v v), p.IsCycle → g ≤ p.length) →
      G.Connected →
      IsExactEdgeExpansion G h →
      4 < h * (g : ℝ) →
      0 < ε →
      ε ≤ 1 →
      (∑ v : V, c v) = 1 →
      (∀ z : Edge G → Bool, D.eval z = tseitinShift G c ε z) →
      ε / ((Fintype.card V : ℝ) - ε) * (2 : ℝ) ^ (h * (Fintype.card V : ℝ) / 6) ≤
        (D.terms.length : ℝ) := by
  intro G _ c d_G g h ε D hn hd_G hreg hg_ge hg hconn hexp hhg hε_pos hε_le hodd hD
  let k : ℕ := min d_G (Nat.ceil (h * (g : ℝ)))
  obtain ⟨hkconn, hk3⟩ :=
    edge_connected_of_girth_expansion G d_G g h hn hd_G hreg hg_ge hg hconn hexp.1 hexp.2.1 hhg
  have hdh_G : 2 * (d_G : ℝ) < h * (Fintype.card V : ℝ) :=
    two_mul_deg_lt_h_mul_card G d_G g h hn hd_G hreg hg_ge hg hconn hexp hhg
  let d : ℕ := Nat.ceil (h * (Fintype.card V : ℝ) / 2) - 1
  have hd_lt_half : (d_G : ℝ) < h * (Fintype.card V : ℝ) / 2 := by linarith
  have hd_add_le : d_G + 1 ≤ Nat.ceil (h * (Fintype.card V : ℝ) / 2) :=
    Nat.add_one_le_ceil_iff.mpr hd_lt_half
  have hd_G_le_d : d_G ≤ d := by dsimp only [d]; omega
  have hd_succ : d + 1 = Nat.ceil (h * (Fintype.card V : ℝ) / 2) := by dsimp only [d]; omega
  have hdeg_le : ∀ v : V, G.degree v ≤ d := fun v => (hreg v).le.trans hd_G_le_d
  have hd_lt : (d : ℝ) < h * (Fintype.card V : ℝ) / 2 := by
    have hceq := (Nat.ceil_eq_iff (by omega : d + 1 ≠ 0)).mp hd_succ.symm
    simpa using hceq.1
  have hdh : 2 * (d : ℝ) < h * (Fintype.card V : ℝ) := by linarith
  have hA1 := theorem_A1_tseitin_lb G c d k h ε D hn hk3 hconn hkconn hdeg_le
    hexp.1 hexp.2.1 hdh hε_pos hε_le hodd hD
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  have hk_inv : 2 / (k : ℝ) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hcoeff : (1 / 3 : ℝ) ≤ 1 - 2 / (k : ℝ) := by linarith
  have hd_ceil_le : h * (Fintype.card V : ℝ) / 2 ≤ ((d + 1 : ℕ) : ℝ) := by
    rw [hd_succ]
    exact Nat.le_ceil _
  have hhh : 0 < h := hexp.1
  have hn_pos : (0 : ℝ) ≤ h * (Fintype.card V : ℝ) / 2 := by positivity
  have hexp_le : h * (Fintype.card V : ℝ) / 6 ≤ (1 - 2 / (k : ℝ)) * ((d + 1 : ℕ) : ℝ) := by
    calc
      h * (Fintype.card V : ℝ) / 6 = (1 / 3 : ℝ) * (h * (Fintype.card V : ℝ) / 2) := by ring
      _ ≤ (1 - 2 / (k : ℝ)) * (h * (Fintype.card V : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hcoeff hn_pos
      _ ≤ (1 - 2 / (k : ℝ)) * ((d + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hd_ceil_le (by linarith)
  have hpow_le : (2 : ℝ) ^ (h * (Fintype.card V : ℝ) / 6) ≤
      (2 : ℝ) ^ ((1 - 2 / (k : ℝ)) * ((d + 1 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  have hM_pos : 0 < (Fintype.card V : ℝ) - ε := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  have hpre_nonneg : 0 ≤ ε / ((Fintype.card V : ℝ) - ε) := div_nonneg hε_pos.le hM_pos.le
  exact (mul_le_mul_of_nonneg_left hpow_le hpre_nonneg).trans hA1

end CorollaryA1_1

end AMCTseitinThreshold
