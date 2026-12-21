/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Is two sided brownian real -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws

/-- A continuous path with independent Brownian halves at the origin. -/
def IsTwoSidedBrownianReal {Ω : Type*} [MeasurableSpace Ω]
    (B : Ω → C(ℝ, ℝ)) (P : Measure Ω) : Prop :=
  IsBrownianReal (fun t ω => B ω (t : ℝ)) P ∧
  IsBrownianReal (fun t ω => B ω (-(t : ℝ))) P ∧
  IndepFun
    (fun ω (t : ℝ≥0) => B ω (t : ℝ))
    (fun ω (t : ℝ≥0) => B ω (-(t : ℝ))) P

end PathLaws

end
