/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileE1ExactWord
import Mathlib.Tactic.Ring

/-! # Exact first quartic scalar shear on the common physical observation -/
@[expose] public section
noncomputable section
open scoped NNReal
namespace C173.Call47

/-- The printed readout trap score, in physical (unweighted) path units. -/
def nativeProfileTrapScoreOnPath {H : ℝ≥0} (α T : ℝ) (y : Call34.BrightPath H) : ℝ :=
  nativeProfileTrapScore α T 16 H (y ⟨0,le_rfl,H.coe_nonneg⟩)
    (y ⟨H,H.coe_nonneg,le_rfl⟩) (nativeProfileReadoutPower y 2)

/-- At two physical springs, the exact native quartic score from E1 differs
by the printed first shear on the same path. This identity does not assert
the stronger identification of the trap polynomial with a separate B5 trap
root derivative. -/
theorem nativeProfile_E1_score_shear {α k κ T : ℝ}
    (hα : α ≠ 0) (hT : T ≠ 0) {H : ℝ≥0} (y : Call34.BrightPath H) :
    nativeProfileE1Score α k T y - nativeProfileE1Score α κ T y =
      3*(nativeProfileDarkVariance α k T-nativeProfileDarkVariance α κ T)*
        nativeProfileTrapScoreOnPath α T y := by
  unfold nativeProfileE1Score nativeProfileTrapScoreOnPath nativeProfileTrapScore
  field_simp
  ring

end C173.Call47
