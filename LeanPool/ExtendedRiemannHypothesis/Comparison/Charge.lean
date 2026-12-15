/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Comparison.LowSignal
import LeanPool.ExtendedRiemannHypothesis.Price.Geometry.Width

/-! # Low charge via width increase -/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Low

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {E : Type}

/-- Per low signal the charge is the log alphabet size times
the increase in width, from adjoining the destination. -/
lemma charge_eq (a : Low Q E) :
    a.charge = Real.log Q.q * ((a.cell ⊔ Cell.seg a.dest).width - a.cell.width) := by
  rw [Cell.width_sup_seg_sub]
  simp only [charge, dest, real_inner_smul_left, axis_inner]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Low
