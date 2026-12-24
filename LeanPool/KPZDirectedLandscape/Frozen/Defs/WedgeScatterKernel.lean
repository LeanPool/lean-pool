/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FiniteWedge
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.OrderedHeat
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.WedgeScatterIntegrand

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace KPZDirectedLandscape

/-- The paper's scattering kernel minus the ordered heat term, for a finite wedge
(landscape.tex lines 674–683). -/
noncomputable def wedgeScatterKernel {m : ℕ} (h : FiniteWedge) (r : Set.Ioi (0 : ℝ))
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (u v : Fin m × ℝ) : ℝ :=
  (∫ a : ℝ, ∫ b : ℝ, wedgeScatterIntegrand h r ξ u v a b).re -
    orderedHeat ξ hξ u.1 v.1 u.2 v.2

end KPZDirectedLandscape

end
