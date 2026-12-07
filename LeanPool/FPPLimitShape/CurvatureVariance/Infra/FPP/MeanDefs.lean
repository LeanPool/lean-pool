/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Hypotheses
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Mean passage time

The expected time from the origin and the lattice embedding identity
used in the directional time-constant proof.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace CurvatureVariance.Infra.FPP

variable {m : ℕ}

/-- The mean passage time `E T(0, x)`. -/
noncomputable def meanTime (P : Measure (Config m)) (x : Vertex m) : ℝ :=
  ∫ ω, (passageTime ω 0 x : ℝ) ∂P

/-- The point of a natural multiple of a vertex. -/
theorem point_nsmul (n : ℕ) (z : Vertex m) : point (n • z) = (n : ℝ) • point z := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, point_add, ih]; push_cast; rw [add_smul, one_smul]

end CurvatureVariance.Infra.FPP
