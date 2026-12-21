/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A9Stein.IsBoundedC1
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Satisfies zero variance stein identity -/

@[expose] public section

open MeasureTheory

namespace GaussianAnalysis

/-- The zero-variance Stein identity with center `m`. -/
def satisfiesZeroVarianceSteinIdentity {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (m : ℝ)
    (P : Measure Ω) : Prop :=
  ∀ F : ℝ → ℝ, isBoundedC1 F →
    Integrable (fun ω => (X ω - m) * F (X ω)) P ∧
    (∫ ω, (X ω - m) * F (X ω) ∂P) = 0

end GaussianAnalysis

end
