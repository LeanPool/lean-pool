/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A1Mollifier.Rescale
public import Mathlib.Analysis.Convolution

/-! # Covariance -/

@[expose] public section

noncomputable section

open scoped Convolution

namespace GaussianAnalysis.RealMollifier

/-- The convolution of the mollifier with itself at scale `ε`. -/
def covariance (φ : RealMollifier) (ε : {a : ℝ // 0 < a}) : ℝ → ℝ :=
  φ.rescale ε ⋆ φ.rescale ε

end GaussianAnalysis.RealMollifier

end
