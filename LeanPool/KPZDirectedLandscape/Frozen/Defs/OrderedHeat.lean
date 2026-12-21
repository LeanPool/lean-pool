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
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.HeatKernel

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace KPZDirectedLandscape

/-- The ordered negative heat contribution in the extended kernel
(landscape.tex lines 681–683 and 695, MQR (4.5)). -/
noncomputable def orderedHeat {m : ℕ} (ξ : Fin m → ℝ) (hξ : StrictMono ξ)
    (i j : Fin m) (v w : ℝ) : ℝ :=
  if hij : i < j then heatKernel ⟨ξ j - ξ i, sub_pos.mpr (hξ hij)⟩ v w else 0

end KPZDirectedLandscape

end
