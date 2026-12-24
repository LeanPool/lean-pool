/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A1Mollifier.Rescale
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A1Mollifier.OrientedInterval
public import Mathlib.Analysis.Convolution

/-! # Interval function -/

@[expose] public section

noncomputable section

open scoped Convolution

namespace GaussianAnalysis.RealMollifier

/-- The mollification of the oriented interval from zero to `y`. -/
def intervalFunction (φ : RealMollifier) (ε : {a : ℝ // 0 < a}) (y : ℝ) : ℝ → ℝ :=
  φ.rescale ε ⋆ orientedInterval y

end GaussianAnalysis.RealMollifier

end
