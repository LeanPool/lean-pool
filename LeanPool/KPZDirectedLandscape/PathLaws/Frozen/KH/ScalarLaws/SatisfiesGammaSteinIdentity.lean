/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.ScalarLaws.IsCompactC1Test
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Satisfies gamma stein identity -/

@[expose] public section

open MeasureTheory Set

namespace PathLaws

def satisfies_gamma_stein_identity (ν : Measure ℝ) (a r : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, is_compact_c1_test (Ioi 0) f →
    Integrable (fun g => g * deriv f g + (a - r * g) * f g) ν ∧
      (∫ g, g * deriv f g + (a - r * g) * f g ∂ν) = 0

end PathLaws

end
