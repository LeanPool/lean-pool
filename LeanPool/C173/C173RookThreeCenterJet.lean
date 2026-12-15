/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173RookThreeCenterNative
public import LeanPool.C173.C173HierarchyNormalizedJet

/-! # Purely native first three Rook/Shrikhande path density jets -/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped BigOperators NNReal ENNReal
namespace C173.RookPath
open Pathwise Hierarchy StaticEq30
open Call38 (PairGraph Site pairStiffness)

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- Actual first three unnormalized conditional jets agree for the native
pair, without any additional treewidth graph-count premise. -/
theorem native_pair_three_observed_jet_cancel
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (u : ℝ) :
    observedActionPolynomial (H := H) R 3 u = observedActionPolynomial S 3 u := by
  funext y
  unfold observedActionPolynomial
  rw [integral_physicalActionJet _ _ _ _ _ (fun r s _ ↦ (native_mixed_action_integral_words _
    (pairStiffness_posDef .rook hα hκ) hT R hiR hH y r s).1),
    integral_physicalActionJet _ _ _ _ _ (fun r s _ ↦ (native_mixed_action_integral_words _
    (pairStiffness_posDef .shrikhande hα hκ) hT S hiS hH y r s).1)]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro j hj
  by_cases h : q+j ≤ 3
  · have hjq := mem_range.mp hj
    simp only [ite_eq_left h]
    rw [native_pair_three_action_cancel (r := q-j) (s := j) (by omega)
      hα hκ hT R S hiR hiS hH y]
  · simp only [ite_eq_right h]

end C173.RookPath
