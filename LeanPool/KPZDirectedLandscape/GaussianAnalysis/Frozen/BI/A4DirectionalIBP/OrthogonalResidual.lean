/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A4DirectionalIBP.UnitDirection

/-! # Orthogonal residual -/

@[expose] public section



namespace GaussianAnalysis

/-- Evaluate the Gaussian family on the component orthogonal to the selected direction. -/
noncomputable def orthogonalResidual {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (W
  : H → Ω → ℝ)
    (g : {g : H // g ≠ 0}) (ω : Ω) (h : H) : ℝ :=
  W (h - inner ℝ h (unitDirection g) • unitDirection g) ω

end GaussianAnalysis

end
