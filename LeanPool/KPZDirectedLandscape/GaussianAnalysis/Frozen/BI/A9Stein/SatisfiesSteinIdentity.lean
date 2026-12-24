/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A9Stein.IsBoundedC1
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Satisfies stein identity -/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace GaussianAnalysis

/-- The Gaussian integration-by-parts identity with mean `m` and variance `v`. -/
def satisfiesSteinIdentity {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (m : ℝ) (v : ℝ≥0)
    (P : Measure Ω) : Prop :=
  ∀ F : ℝ → ℝ, isBoundedC1 F →
    Integrable (fun ω => (X ω - m) * F (X ω)) P ∧
    Integrable (fun ω => deriv F (X ω)) P ∧
    (∫ ω, (X ω - m) * F (X ω) ∂P) =
      (v : ℝ) * ∫ ω, deriv F (X ω) ∂P

end GaussianAnalysis

end
