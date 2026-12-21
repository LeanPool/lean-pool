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

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace KPZDirectedLandscape

/-- A real height at each site of a finite nonempty support, with height `−∞` elsewhere
(landscape.tex lines 225–229). -/
structure FiniteWedge where
  /-- The spatial sites of the finite wedge. -/
  sites : Finset ℝ
  nonempty : sites.Nonempty
  /-- The initial height assigned to each site of the wedge. -/
  height : sites → ℝ

end KPZDirectedLandscape

end
