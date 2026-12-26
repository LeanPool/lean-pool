/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # Compensated brownian exponential -/

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

/-- The exponential of a Brownian linear functional with its covariance compensation. -/
noncomputable def compensatedBrownianExponential
    {Ω ι : Type*} [Fintype ι] {T : ℝ≥0}
    (X : Iic T → Ω → EuclideanSpace ℝ ι) (θ : EuclideanSpace ℝ ι) :
    Iic T → Ω → ℂ :=
  fun u ω => Complex.exp
    (Complex.I * (inner ℝ θ (X u ω) : ℂ) +
      ((‖θ‖ ^ 2 * (u.val : ℝ) / 2 : ℝ) : ℂ))

end PathLaws

end
