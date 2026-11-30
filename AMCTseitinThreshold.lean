import AMCTseitinThreshold.AMCModel
import AMCTseitinThreshold.AMCTseitinLowerBound
import AMCTseitinThreshold.AMCChebyshevUpperBound
import AMCTseitinThreshold.AMCWeakParityRank

namespace AMCTseitinThreshold

/-- Unified entry-point theorem bundling our resolution of `arXiv:2611.01055v1` / `ECCC TR26-305`
    Section 5 Open Problem #3:
    exact `2^(-Θ(n))` Tseitin phase transition (`theorem_A1_tseitin_lb`,
    `corollary_A1_1_subsumes_part_thm324`, `lemma_A2_1_chebyshev_weak_parity_ub`,
    `theorem_A2_2_cutwidth_tseitin_ub`, `corollary_A2_3_phase_transition_scale`),
    weak-parity bias threshold & unconditional `k ≥ 4` Chen–Moitra (STOC 2019) upgrade
    (`theorem_B1_weak_parity_bias_lb`, `corollary_B1_chen_moitra_upgrade`),
    subspace-splitting lower bound `2s - 2` (`theorem_B2_1_subspace_splitting_lb`),
    exact `r_min(4) = 6` (`theorem_B2_2_rmin_4_exact`),
    and symmetric 1-spike Hermite barrier + tight `s = 5, r = 11` witness
    (`theorem_B2_3_symmetric_1spike_hermite_barrier`, `theorem_B2_3_s5_tight_witness`). -/
theorem main_theorems_summary.{u} :
    (∀ {V : Type u} [DecidableEq V] [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 2)
      (d k : ℕ) (h ε : ℝ) (D : NonnegProductDecomp (Edge G)),
      2 ≤ Fintype.card V → 3 ≤ k → G.Connected → IsKEdgeConnected G k →
      (∀ v, G.degree v ≤ d) → 0 < h →
      (∀ S : Finset V, 0 < S.card → 2 * S.card ≤ Fintype.card V →
        h * (S.card : ℝ) ≤ ((cutEdges G S).card : ℝ)) →
      2 * (d : ℝ) < h * (Fintype.card V : ℝ) →
      0 < ε → ε ≤ 1 → (∑ v : V, c v) = 1 →
      (∀ z : Edge G → Bool, D.eval z = tseitinShift G c ε z) →
      ε / ((Fintype.card V : ℝ) - ε) * (2 : ℝ) ^ ((1 - 2 / (k : ℝ)) * ((d + 1 : ℕ) : ℝ)) ≤
        (D.terms.length : ℝ)) ∧
    (∀ {V : Type u} [DecidableEq V] [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 2)
      (d_G g : ℕ) (h ε : ℝ) (D : NonnegProductDecomp (Edge G)),
      2 ≤ Fintype.card V → 3 ≤ d_G → (∀ v : V, G.degree v = d_G) → 3 ≤ g →
      (∀ (v : V) (p : G.Walk v v), p.IsCycle → g ≤ p.length) →
      G.Connected → IsExactEdgeExpansion G h → 4 < h * (g : ℝ) →
      0 < ε → ε ≤ 1 → (∑ v : V, c v) = 1 →
      (∀ z : Edge G → Bool, D.eval z = tseitinShift G c ε z) →
      ε / ((Fintype.card V : ℝ) - ε) * (2 : ℝ) ^ (h * (Fintype.card V : ℝ) / 6) ≤
        (D.terms.length : ℝ)) ∧
    (∀ (s : ℕ) (θ : ℝ), 2 ≤ s → |θ| ≤ deltaCheb s →
      ∃ D : NonnegProductDecomp (Fin s),
        D.terms.length ≤ s ^ 2 ∧
        ∀ z : Fin s → Bool, D.eval z = 1 + θ * chi Finset.univ z) ∧
    (∀ {V : Type u} [DecidableEq V] [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 2)
      (Δ w : ℕ) (ε : ℝ),
      2 ≤ Fintype.card V → G.Connected → (∀ u : V, G.degree u ≤ Δ) → (∑ u : V, c u) = 1 →
      ∀ (v : Fin (Fintype.card V) ≃ V),
        (∀ i : Fin (Fintype.card V), (cutEdges G (prefVerts v i)).card ≤ w) →
        0 < ε → ε ≤ 1 → (2 ≤ w → ε ≤ (1 : ℝ) / (2 : ℝ) ^ (2 * w - 3)) →
        ∃ D : NonnegProductDecomp (Edge G),
          (∀ z : Edge G → Bool, D.eval z = tseitinShift G c ε z) ∧
          D.terms.length ≤ 2 ^ (Δ - 1) * Fintype.card V * max 1 (w ^ 2)) ∧
    (∀ {V : Type u} [DecidableEq V] [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 2)
      (Δ k w : ℕ) (h : ℝ),
      2 ≤ Fintype.card V → 3 ≤ k → G.Connected → IsKEdgeConnected G k →
      (∀ u : V, G.degree u ≤ Δ) → 0 < h →
      (∀ S : Finset V, 0 < S.card → 2 * S.card ≤ Fintype.card V →
        h * (S.card : ℝ) ≤ ((cutEdges G S).card : ℝ)) →
      2 * (Δ : ℝ) < h * (Fintype.card V : ℝ) → (∑ u : V, c u) = 1 →
      ∀ (v : Fin (Fintype.card V) ≃ V),
        (∀ i : Fin (Fintype.card V), (cutEdges G (prefVerts v i)).card ≤ w) →
        let c₁ : ℝ := (1 - 2 / (k : ℝ)) * h / 2
        0 < c₁ ∧
        (∀ (δ ε : ℝ) (D : NonnegProductDecomp (Edge G)),
          0 < ε → ε ≤ 1 → (2 : ℝ) ^ (-(c₁ - δ) * (Fintype.card V : ℝ)) ≤ ε →
          (∀ z : Edge G → Bool, D.eval z = tseitinShift G c ε z) →
          (1 / (Fintype.card V : ℝ)) * (2 : ℝ) ^ (δ * (Fintype.card V : ℝ)) ≤
            (D.terms.length : ℝ)) ∧
        (∀ (ε : ℝ), 0 < ε → ε ≤ min (1 : ℝ) ((1 : ℝ) / (2 : ℝ) ^ (2 * w - 3)) →
          ∃ D : NonnegProductDecomp (Edge G),
            (∀ z : Edge G → Bool, D.eval z = tseitinShift G c ε z) ∧
            D.terms.length ≤ 2 ^ (Δ - 1) * Fintype.card V * max 1 (w ^ 2))) ∧
    (∀ (s : ℕ) (θ : ℝ) (D : NonnegProductDecomp (Fin s)),
      1 ≤ s → |θ| ≤ 1 →
      (∀ z : Fin s → Bool, D.eval z = 1 + θ * chi Finset.univ z) →
      |θ| / (1 + |θ|) * (2 : ℝ) ^ s ≤ (D.terms.length : ℝ)) ∧
    ((∀ (k : ℕ), 4 ≤ k →
      let s := Nat.sqrt k
      let θ : ℝ := (1 : ℝ) / (2 : ℝ) ^ (2 * s - 3)
      ∃ D : NonnegProductDecomp (Fin s),
        D.terms.length ≤ k ∧
        (∀ z : Fin s → Bool, D.eval z = 1 + θ * chi Finset.univ z) ∧
        let p : (Fin s → Bool) → ℝ := fun z => D.eval z / (2 : ℝ) ^ s
        (∀ z, 0 ≤ p z) ∧ (∑ z, p z) = 1 ∧
        (1 / 2 : ℝ) * ∑ z, |p z - 1 / (2 : ℝ) ^ s| = θ / 2 ∧
        θ / 4 = (1 : ℝ) / (2 : ℝ) ^ (2 * s - 1)) ∧
     (∀ (k : ℕ), 4 ≤ k →
      (2 * (k : ℝ)) ^ (-(Real.sqrt (k : ℝ))) / 4 < (1 : ℝ) / (2 : ℝ) ^ (2 * Nat.sqrt k - 1))) ∧
    (∀ (s : ℕ) (θ : ℝ) (D : NonnegProductDecomp (Fin s)),
      2 ≤ s → θ ≠ 0 →
      (∀ z : Fin s → Bool, D.eval z = 1 + θ * chi Finset.univ z) →
      2 * s - 2 ≤ D.terms.length) ∧
    ((∃ D : NonnegProductDecomp (Fin 4),
      D.terms.length = 6 ∧
      ∀ z : Fin 4 → Bool, D.eval z = 1 + (1 / 343 : ℝ) * chi Finset.univ z) ∧
     (∀ (θ : ℝ) (D : NonnegProductDecomp (Fin 4)),
      θ ≠ 0 → (∀ z : Fin 4 → Bool, D.eval z = 1 + θ * chi Finset.univ z) →
      6 ≤ D.terms.length)) ∧
    (∀ (s L M : ℕ) (θ : ℝ) (D : Sym1SpikeDecomp s L M),
      3 ≤ s → θ ≠ 0 →
      (∀ z : Fin s → Bool, D.toDecomp.eval z = 1 + θ * chi Finset.univ z) →
      s - 2 ≤ 2 * L ∧
      (Even s → (2 * L = s - 2 → (∀ t : Fin L, D.c t ≠ 0) ∧ 2 ≤ M) ∧
        s ^ 2 - 2 * s + 4 ≤ 2 * (L * s + M)) ∧
      (Odd s → s - 1 ≤ 2 * L ∧ (2 * L = s - 1 → 1 ≤ M) ∧
        s ^ 2 - s + 2 ≤ 2 * (L * s + M)) ∧
      s * (s - 2) + 4 ≤ 2 * (L * s + M)) ∧
    (s5Witness.toDecomp.terms.length = 11 ∧
      (∀ z : Fin 5 → Bool,
        s5Witness.toDecomp.eval z = 1 + (1 / 256 : ℝ) * chi Finset.univ z) ∧
      (∀ (L M : ℕ) (θ : ℝ) (D : Sym1SpikeDecomp 5 L M),
        θ ≠ 0 → (∀ z : Fin 5 → Bool, D.toDecomp.eval z = 1 + θ * chi Finset.univ z) →
        11 ≤ D.toDecomp.terms.length)) :=
  ⟨fun {_V} _ _ G _ c d k h ε D => theorem_A1_tseitin_lb.{u} G c d k h ε D,
   fun {_V} _ _ G _ c d_G g h ε D => corollary_A1_1_subsumes_part_thm324.{u} G c d_G g h ε D,
   lemma_A2_1_chebyshev_weak_parity_ub,
   theorem_A2_2_cutwidth_tseitin_ub.{u},
   corollary_A2_3_phase_transition_scale.{u},
   theorem_B1_weak_parity_bias_lb,
   corollary_B1_chen_moitra_upgrade,
   theorem_B2_1_subspace_splitting_lb,
   theorem_B2_2_rmin_4_exact,
   theorem_B2_3_symmetric_1spike_hermite_barrier,
   theorem_B2_3_s5_tight_witness⟩

end AMCTseitinThreshold
