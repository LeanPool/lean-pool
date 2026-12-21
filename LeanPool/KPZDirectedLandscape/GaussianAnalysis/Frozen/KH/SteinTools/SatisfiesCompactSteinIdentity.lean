/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Support

/-! # Satisfies compact stein identity -/

@[expose] public section

open MeasureTheory NNReal

namespace GaussianAnalysis

/-- The Gaussian integration-by-parts identity restricted to compactly supported `C¹` tests. -/
def satisfiesCompactSteinIdentity
    {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (m : ℝ) (v : ℝ≥0)
    (P : Measure Ω) : Prop :=
  ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
    Integrable (fun ω => (X ω - m) * f (X ω)) P ∧
      Integrable (fun ω => deriv f (X ω)) P ∧
      (∫ ω, (X ω - m) * f (X ω) ∂P) =
        (v : ℝ) * ∫ ω, deriv f (X ω) ∂P

end GaussianAnalysis

end
