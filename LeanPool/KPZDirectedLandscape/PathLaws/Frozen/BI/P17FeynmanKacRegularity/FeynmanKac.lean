/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P17FeynmanKacRegularity.FeynmanKacWeight
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Feynman kac -/

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal ENNReal

/-- The Feynman–Kac integral of the exponential weight against the given path measure. -/
noncomputable def feynmanKac {ι : Type*} [Fintype ι]
    (μ : Measure (ι → C(ℝ≥0, ℝ))) (D : SmoothFeynmanKacData ι)
    (q : ℝ≥0) (x : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal (feynmanKacWeight D q x w) ∂μ

end PathLaws

end
