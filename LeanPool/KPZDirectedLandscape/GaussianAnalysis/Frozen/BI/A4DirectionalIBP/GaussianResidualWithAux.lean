/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A4DirectionalIBP.OrthogonalResidual

/-! # Gaussian residual with aux -/

@[expose] public section



namespace GaussianAnalysis

/-- The orthogonal Gaussian residual together with the auxiliary random input. -/
noncomputable def gaussianResidualWithAux {H Ω A : Type*} [NormedAddCommGroup H] [InnerProductSpace
  ℝ H] (W : H → Ω → ℝ)
    (g : {g : H // g ≠ 0}) (U : Ω → A) (ω : Ω) : (H → ℝ) × A :=
  (orthogonalResidual W g ω, U ω)

end GaussianAnalysis

end
