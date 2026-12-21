/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A4DirectionalIBP.ScalarSectionDerivative
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A4DirectionalIBP.GaussianResidualWithAux

/-! # Gaussian directional derivative -/

@[expose] public section



namespace GaussianAnalysis

/-- The derivative of the scalar section along the normalized Gaussian direction. -/
noncomputable def gaussianDirectionalDerivative {H Ω A : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] (W : H → Ω → ℝ)
    (g : {g : H // g ≠ 0}) (U : Ω → A)
    (q : ℝ × ((H → ℝ) × A) → ℝ) (ω : Ω) : ℝ :=
  ‖g.val‖ * scalarSectionDerivative q
    (W (unitDirection g) ω, gaussianResidualWithAux W g U ω)

end GaussianAnalysis

end
