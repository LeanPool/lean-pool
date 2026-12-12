/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173RookFourthMixedCancel
public import LeanPool.C173.C173RookThreeCenterJet
import Mathlib.Tactic.Ring

/-! # The native raw fourth path coefficient in the actual fixed window -/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped BigOperators NNReal ENNReal
namespace C173.RookPath
open Pathwise Hierarchy StaticEq30
open Call38 (PairGraph Site pairStiffness)

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- Literal conditional quartic-in-linear-action contribution, with its
Taylor factorial and the same original shifted harmonic kernel. -/
def observedFourthPure {H : ℝ≥0} {K : Matrix Site Site ℝ} {T : ℝ}
    (R : GibbsQuarticPath P K 0 0 T) (y : Call34.BrightPath H) : ℝ :=
  (∫ x, (physicalActionA K T H (extendPath H.coe_nonneg x))^4
    ∂Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y) / 24

/-- Before normalization the only surviving fourth coefficient is the
difference of the physical four-center A⁴ contributions. The A² B
and B² contributions have at most three centers and cancel. -/
theorem native_pair_fourth_raw_polynomial
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (u : ℝ) (y : Call34.BrightPath H) :
    observedActionPolynomial R 4 u y - observedActionPolynomial S 4 u y =
      u^4 * (observedFourthPure R y - observedFourthPure S y) := by
  have hEq (r s : ℕ) (h : r+s ≤ 3) :=
    native_pair_center_bounded_action_cancel h hα hκ hT R S hiR hiS hH y
  unfold observedActionPolynomial observedFourthPure
  rw [integral_physicalActionJet _ _ _ _ _ (fun r s _ ↦ (native_mixed_action_integral_words _
    (pairStiffness_posDef .rook hα hκ) hT R hiR hH y r s).1),
    integral_physicalActionJet _ _ _ _ _ (fun r s _ ↦ (native_mixed_action_integral_words _
    (pairStiffness_posDef .shrikhande hα hκ) hT S hiS hH y r s).1)]
  norm_num [Finset.sum_range_succ]
  have e00 := hEq 0 0 (by decide)
  have e10 := hEq 1 0 (by decide)
  have e01 := hEq 0 1 (by decide)
  have e20 := hEq 2 0 (by decide)
  have e11 := hEq 1 1 (by decide)
  have e02 := hEq 0 2 (by decide)
  have e30 := hEq 3 0 (by decide)
  have e21 := hEq 2 1 (by decide)
  norm_num at e00 e10 e01 e20 e11 e02 e30 e21
  rw [e00,e10,e01,e20,e11,e02,e30,e21]
  ring

end C173.RookPath
