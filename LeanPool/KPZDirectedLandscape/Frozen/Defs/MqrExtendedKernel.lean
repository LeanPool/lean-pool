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
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.MqrHeightIntegrand

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace KPZDirectedLandscape

/-- The extended kernel in equation (4.5) of MQR's Acta edition, split at zero.
The three products are the
left-hit, right-hit and both-hit terms (landscape.tex lines 695–705). -/
noncomputable def mqrExtendedKernel {m : ℕ} (h : FiniteWedge) (r : Set.Ioi (0 : ℝ))
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (u v : Fin m × ℝ) : ℝ :=
  (∫ z : ℝ, mqrHeightIntegrand h r ξ u v z) - orderedHeat ξ hξ u.1 v.1 u.2 v.2

end KPZDirectedLandscape

end
