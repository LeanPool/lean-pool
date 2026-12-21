/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Basic
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.TodaState
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.TodaGeneratorValue

/-! # Has toda generator -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

def has_toda_generator (N : ℕ) (ψ : TodaState N → ℝ)
    (K : ℝ≥0 → Kernel (TodaState N) (TodaState N)) : Prop :=
  ∀ (x : TodaState N) (f : TodaState N → ℝ),
    ContDiff ℝ ∞ f → HasCompactSupport f →
    (∀ t : ℝ≥0, Integrable f (K t x)) ∧
    ∃ r : ℝ, toda_generator_value N ψ f x r ∧
      HasDerivWithinAt (fun t : ℝ => ∫ y, f y ∂K t.toNNReal x) r (Set.Ici 0) 0

end PathLaws.Polymer.OCY

end
