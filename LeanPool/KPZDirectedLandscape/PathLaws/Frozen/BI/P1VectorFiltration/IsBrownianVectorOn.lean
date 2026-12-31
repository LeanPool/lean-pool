/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Process.Adapted

/-! # Is brownian vector on -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

/-- A Brownian vector process with covariance `a` on the given filtered time interval. -/
structure IsBrownianVectorOn {Ω : Type*} {ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
  [DecidableEq ι]
    (ℱ : Filtration ℝ≥0 mΩ) (a : Matrix ι ι ℝ) (T : ℝ≥0)
    (B : Set.Iic T → Ω → EuclideanSpace ℝ ι)
    (P : Measure Ω) : Prop where
  probability : IsProbabilityMeasure P
  posSemidef : a.PosSemidef
  zero : ∀ᵐ ω ∂P, B ⟨0, T.val_nonneg⟩ ω = 0
  adapted : ∀ u : Set.Iic T, Measurable[ℱ u.val] (B u)
  continuous : ∀ᵐ ω ∂P,
    Continuous (fun u : Set.Iic T => B u ω)
  hasLaw_sub : ∀ s t : Set.Iic T, s ≤ t →
    HasLaw (fun ω => B t ω - B s ω)
      (multivariateGaussian 0
        (((t.val : ℝ) - (s.val : ℝ)) • a)) P
  indep_past : ∀ s t : Set.Iic T, s ≤ t →
    Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω)
        (inferInstance : MeasurableSpace (EuclideanSpace ℝ ι)))
      (ℱ s.val) P

end PathLaws

end
