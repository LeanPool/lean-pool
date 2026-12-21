/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier

/-! # Rescale -/

@[expose] public section

noncomputable section



namespace GaussianAnalysis.RealMollifier

/-- Scale the real mollifier by `ε`, preserving its integral. -/
def rescale (φ : RealMollifier) (ε : {a : ℝ // 0 < a}) (x : ℝ) : ℝ :=
  (ε : ℝ)⁻¹ * φ.toFun (x / (ε : ℝ))

end GaussianAnalysis.RealMollifier

end
