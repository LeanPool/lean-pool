/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Brownian.Fdd.Increment
public import Mathlib.Analysis.Real.Sqrt

/-! Signed-time normalization of a continuous Brownian path along a ray. -/

public section

open scoped NNReal

namespace KPZDirectedLandscape.Brownian

/-- Remove signed-time drift and normalize to unit diffusion along the selected ray. -/
@[expose] noncomputable def standardizedHalf (d : ℝ≥0) (m : ℝ)
    (time : ℝ≥0 → ℝ) (t : ℝ≥0) (f : C(ℝ, ℝ)) : ℝ :=
  (Real.sqrt (d : ℝ))⁻¹ * (f (time t) - m * time t)

end KPZDirectedLandscape.Brownian
