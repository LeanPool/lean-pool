/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173RookThreeCenterWick
public import LeanPool.C173.C173HierarchyMixedAction
public import LeanPool.C173.C173Call43ConditionalLabelsCandidate
public import LeanPool.C173.C173StaticEq30ScalarKernel

/-! # Original mixed-time action powers for the fixed Rook/Shrikhande pair -/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal BigOperators

namespace C173.RookPath
open Pathwise Hierarchy Call40 Call44
open Call35 (Color)
open Call38 (PairGraph Site pairStiffness darkCovEntry temporal darkRate)
open StaticEq30 (pairSimpleGraph pairStiffness_eq_harmonicGraphMatrix)

private def slotFlag (b : Bool) : Fin 2 := if b then 1 else 0

private def pairTimeWeight {n : ℕ} {H : ℝ} (α κ T : ℝ) (t : Fin n → Horizon H)
    (k : Color) (p q : Fin n × Bool) : ℝ :=
  let p₀ := temporal T (darkRate α κ true) (t p.1).val (t q.1).val (slotFlag p.2) (slotFlag q.2)
  let q₀ := temporal T (darkRate α κ false) (t p.1).val (t q.1).val (slotFlag p.2) (slotFlag q.2)
  match k with
  | .identity => (p₀ + q₀)/2
  | .adjacency => (p₀-q₀)/4
  | .free => (q₀-2 * p₀)/16

private theorem actual_tuple_labels (G : PairGraph) (α κ : ℝ) {n : ℕ} {H : ℝ}
    (site : Fin n → Site) (t : Fin n → Horizon H) :
    hierarchyLegs (pairStiffness G α κ) site t =
    Call43.pairLabels G α κ (fun p ↦ slotFlag p.2) (fun p ↦ site p.1) (fun p ↦ t p.1) := by
  have h : hierarchyLegRow (pairStiffness G α κ) site =
      fun p : Fin n × Bool ↦ Call43.pairLegRow G α κ (slotFlag p.2) (site p.1) := by
    funext p i
    rcases p with ⟨j, b⟩
    cases b <;> simp [hierarchyLegRow, Call43.pairLegRow, slotFlag, Matrix.one_apply]
  unfold hierarchyLegs Call43.pairLabels
  rw [h]

private theorem actual_cov_array (G : PairGraph) (α κ T : ℝ) {n : ℕ} {H : ℝ}
    (site : Fin n → Site) (t : Fin n → Horizon H) (p q : Fin n × Bool) :
    darkCovEntry G α κ T (t p.1).val (t q.1).val (slotFlag p.2) (slotFlag q.2) (site p.1)
      (site q.1) =
      flaggedSelected G site (pairTimeWeight α κ T t) .identity p q +
      flaggedSelected G site (pairTimeWeight α κ T t) .adjacency p q +
      flaggedSelected G site (pairTimeWeight α κ T t) .free p q := by
  rw [Call43.real_dark_covariance_IAJ]
  dsimp only [pairTimeWeight, flaggedSelected]
  by_cases hI : site p.1 = site q.1
  · have hd (i : Site) : Call38.adj G i i = false := by
      have h := (Call38.adjacency_relations G).2.1 i
      cases e : Call38.adj G i i
      · rfl
      · simp [Call38.A, e] at h
    rw [hI]
    simp [Call38.diag, Call38.A, hd]
  · cases hA : Call38.adj G (site p.1) (site q.1) <;>
      simp [Call38.diag, Call38.A, hI, hA]

private theorem pair_posDef (G : PairGraph) {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) :
    (pairStiffness G α κ).PosDef := by
  rw [pairStiffness_eq_harmonicGraphMatrix]
  exact RootDensity.harmonicGraphMatrix_posDef (pairSimpleGraph G) hα hκ

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

private theorem native_tuple_wick_rewrite (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T) (hiR : R.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (y : Call34.BrightPath H)
    {n : ℕ} (kind : Fin n → VertexKind) (site : Fin n → Site) (t : Fin n → Horizon (H : ℝ)) :
    (∫ x, Call29.occurrenceProduct (hierarchyLegs (pairStiffness G α κ) site t x) (tupleLegs kind)
      ∂Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y) =
    Call17.wickFuel (fun p : Fin n × Bool ↦ α ^ (slotFlag p.2).val * (y (t p.1)/16))
      (fun p q ↦ flaggedSelected G site (pairTimeWeight α κ T t) .identity p q +
        flaggedSelected G site (pairTimeWeight α κ T t) .adjacency p q +
        flaggedSelected G site (pairTimeWeight α κ T t) .free p q)
      (tupleLegs kind).length (tupleLegs kind) := by
  rw [actual_tuple_labels]
  let a (p : Fin n × Bool) := slotFlag p.2
  have h := Call43.native_pair_conditional_occurrence G (pair_posDef G hα hκ) hα hκ hT R hiR hH y
    a (fun p ↦ site p.1) (fun p ↦ t p.1) (tupleLegs kind)
  exact h.trans (congrArg (fun cov ↦ Call17.wickFuel _ cov (tupleLegs kind).length (tupleLegs kind))
    (funext fun p ↦ funext (actual_cov_array G α κ T site t p)))

/-- Original conditional tuple integrands on the two physical graphs
agree at all physical clock placements through three original centers. -/
theorem native_pair_three_tuple_cancel {n : ℕ} (hn : n ≤ 3)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (y : Call34.BrightPath H)
    (kind : Fin n → VertexKind) (t : Fin n → Horizon (H : ℝ)) :
    hierarchyTupleIntegrand (pairStiffness .rook α κ) T
      (Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y) kind t =
    hierarchyTupleIntegrand (pairStiffness .shrikhande α κ) T
      (Call34.shiftedDarkKernel (P'.map (Call34.darkProject ∘ S.stateSegment H)) y) kind t := by
  unfold hierarchyTupleIntegrand
  congr 1
  simp_rw [native_tuple_wick_rewrite .rook hα hκ hT R hiR hH y kind _ t,
    native_tuple_wick_rewrite .shrikhande hα hκ hT S hiS hH y kind _ t]
  exact three_center_wick_cancel hn _ _ _

/-- Original conditional action moments agree through physical order three,
with both endpoints and all ordinary bulk clocks integrated exactly. -/
theorem native_pair_three_action_cancel {r s : ℕ} (ho : r + 2 * s ≤ 3)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (y : Call34.BrightPath H) :
    (∫ x, (physicalActionA (pairStiffness .rook α κ) T H (extendPath H.coe_nonneg x)) ^ r *
      (physicalActionB T H (extendPath H.coe_nonneg x)) ^ s
      ∂Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y) =
    ∫ x, (physicalActionA (pairStiffness .shrikhande α κ) T H (extendPath H.coe_nonneg x)) ^ r *
      (physicalActionB T H (extendPath H.coe_nonneg x)) ^ s
      ∂Call34.shiftedDarkKernel (P'.map (Call34.darkProject ∘ S.stateSegment H)) y := by
  have hR := (native_mixed_action_integral_words _ (pair_posDef .rook hα hκ)
    hT R hiR hH y r s).2
  have hS := (native_mixed_action_integral_words _ (pair_posDef .shrikhande hα hκ)
    hT S hiS hH y r s).2
  rw [hR, hS]
  apply congrArg List.sum
  apply List.map_congr_left
  intro word hword
  have hlen := mixed_action_words_length r s word hword
  apply integral_congr_ae
  exact Eventually.of_forall fun t ↦ native_pair_three_tuple_cancel (by omega) hα hκ hT R S
    hiR hiS hH y word.get t

end C173.RookPath
