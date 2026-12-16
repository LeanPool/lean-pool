/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The mean of the minimum of two costs with a lag on the second cost. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

/-- The expected minimum of the two lagged costs. -/
@[expose] noncomputable def minLagMean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (UA UB : Ω → ℝ) (c : ℝ) : ℝ :=
  ∫ ω, min (UA ω) (UB ω + c) ∂P

end FPPCurvature
