/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.NNReal.Defs

/-! # Brownian coordinate difference -/

@[expose] public section

open scoped NNReal

namespace PathLaws

/-- The difference between Brownian coordinates `i` and `j`. -/
def brownianCoordinateDifference {Ω : Type*} {ι : Type*} {T : ℝ≥0}
    (B : Set.Iic T → Ω → EuclideanSpace ℝ ι) (i j : ι) :
    Set.Iic T → Ω → EuclideanSpace ℝ (Fin 1) :=
  fun u ω => WithLp.toLp 2 (fun _ : Fin 1 => B u ω j - B u ω i)

end PathLaws

end
