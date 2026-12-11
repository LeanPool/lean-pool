/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173RookThreeCenterNative

/-! # Fourth physical order, with at most three original mixed-action centers -/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal BigOperators

namespace C173.RookPath
open Pathwise Hierarchy Call40 Call44
open Call35 (Color)
open Call38 (PairGraph Site pairStiffness darkCovEntry temporal darkRate)
open StaticEq30 (pairSimpleGraph pairStiffness_eq_harmonicGraphMatrix)

private theorem pair_posDef (G : PairGraph) {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) :
    (pairStiffness G α κ).PosDef := by
  rw [pairStiffness_eq_harmonicGraphMatrix]
  exact RootDensity.harmonicGraphMatrix_posDef (pairSimpleGraph G) hα hκ

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- The original conditional action powers cancel whenever there are at
most three centers. In particular A² B and B² cancel at physical fourth
order, leaving only the literal four-center A⁴ term. -/
theorem native_pair_center_bounded_action_cancel {r s : ℕ} (ho : r + s ≤ 3)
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
