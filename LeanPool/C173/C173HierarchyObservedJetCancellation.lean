/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173HierarchyMixedAction

/-! # Exact common conditional Taylor polynomial on the finite observation window -/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped BigOperators NNReal ENNReal

namespace C173.Hierarchy
open Pathwise Call04 RootDensity

variable {U V Ω Ω' : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [Nonempty U] [Nonempty V]

/-- The entire unnormalized conditional Taylor polynomial is the same for
both physical harmonic graphs, through the literal order w+1. -/
theorem native_regular_hierarchy_observed_jet_cancel {w : ℕ} (hw : 2 ≤ w)
    (G : SimpleGraph U) [DecidableRel G.Adj] (G' : SimpleGraph V) [DecidableRel G'.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) (hd' : G'.IsRegularOfDegree d)
    (hSize : Fintype.card U = Fintype.card V) (ha : Agree G.Adj G'.Adj w)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (S : GibbsQuarticPath P' (harmonicGraphMatrix G' α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (y : Call34.BrightPath H) (u : ℝ) :
    (∫ x, physicalActionJet (w+1)
      (physicalActionA (harmonicGraphMatrix G α κ) T H (extendPath H.coe_nonneg x))
      (physicalActionB T H (extendPath H.coe_nonneg x)) u
      ∂Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y) =
    ∫ x, physicalActionJet (w+1)
      (physicalActionA (harmonicGraphMatrix G' α κ) T H (extendPath H.coe_nonneg x))
      (physicalActionB T H (extendPath H.coe_nonneg x)) u
      ∂Call34.shiftedDarkKernel (P'.map (Call34.darkProject ∘ S.stateSegment H)) y := by
  rw [integral_physicalActionJet _ _ _ _ _ (fun r s _ ↦ (native_mixed_action_integral_words _
    (harmonicGraphMatrix_posDef G hα hκ) hT R hiR hH y r s).1),
    integral_physicalActionJet _ _ _ _ _ (fun r s _ ↦ (native_mixed_action_integral_words _
    (harmonicGraphMatrix_posDef G' hα hκ) hT S hiS hH y r s).1)]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro j hj
  by_cases h : q + j ≤ w+1
  · have hjq := mem_range.mp hj
    simp only [ite_eq_left h]
    rw [native_regular_hierarchy_mixed_action_cancel (r := q - j) (s := j) hw (by omega)
      G G' hd hd' hSize ha hα hκ hT R S hiR hiS hH y]
  · simp only [ite_eq_right h]

/-- The zero-degree Taylor polynomial of the unnormalized action is one. -/
theorem physicalActionJet_zero (a b u : ℝ) : physicalActionJet 0 a b u = 1 := by
  simp [physicalActionJet, actionJetRow]

end C173.Hierarchy
