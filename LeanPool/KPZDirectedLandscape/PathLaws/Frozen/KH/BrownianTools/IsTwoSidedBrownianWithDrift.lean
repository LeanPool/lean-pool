/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.BrownianTools.LinearDriftPath
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.TwoSided

/-! # Is two sided brownian with drift -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
universe u v

namespace PathLaws

/-- The law of a two-sided Brownian path with diffusivity `d` and drift `m`. -/
def isTwoSidedBrownianWithDrift
    {Ω : Type u} [MeasurableSpace Ω]
    (B : Ω → C(ℝ, ℝ)) (P : Measure Ω) (d m : ℝ) : Prop :=
  0 < d ∧ IsTwoSidedBrownianReal
    (fun ω => (Real.sqrt d)⁻¹ • (B ω - linearDriftPath m)) P

end PathLaws

end
