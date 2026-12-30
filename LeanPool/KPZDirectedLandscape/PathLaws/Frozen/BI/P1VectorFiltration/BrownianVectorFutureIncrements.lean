/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.NNReal.Defs

/-! # Brownian vector future increments -/

@[expose] public section

open scoped NNReal

namespace PathLaws

/-- The vector of future increments read relative to the observation time `s`. -/
def brownianVectorFutureIncrements {Ω : Type*} {ι : Type*} {T : ℝ≥0}
    (B : Set.Iic T → Ω → EuclideanSpace ℝ ι) (s : Set.Iic T) :
    Ω → Set.Icc s.val T → EuclideanSpace ℝ ι :=
  fun ω u => B ⟨u.val, u.property.2⟩ ω - B s ω

end PathLaws

end
