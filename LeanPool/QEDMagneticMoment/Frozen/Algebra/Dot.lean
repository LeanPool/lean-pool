/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.Frozen.Algebra.Metric
public import Mathlib.Algebra.BigOperators.Fin

/-! # `dot` in Dirac and Minkowski algebra -/

@[expose] public section

namespace QED.Minkowski

/-- The Minkowski bilinear form `p·k = g_{μν} p^μ k^ν`. -/
def dot (p k : Fin 4 → ℝ) : ℝ :=
  ∑ μ, ∑ ν, metric μ ν * p μ * k ν

end QED.Minkowski

end
