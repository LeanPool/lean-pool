/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A1Mollifier.Covariance
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Covariance primitive -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace GaussianAnalysis.RealMollifier

/-- The integral of the mollified covariance from zero to displacement `d`. -/
def covariancePrimitive (φ : RealMollifier) (ε : {a : ℝ // 0 < a}) (d : ℝ) : ℝ :=
  ∫ z in 0..d, φ.covariance ε z

end GaussianAnalysis.RealMollifier

end
