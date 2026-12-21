/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P7OccupationExponential.OccupationTimeMeasure
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Drift corrected process -/

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal ENNReal

/-- The path obtained by subtracting the time integral of the prescribed drift from `B`. -/
noncomputable def driftCorrectedProcess
    {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ≥0} (B : Iic T → Ω → E) (U : Ω → C(Iic T, E)) :
    Iic T → Ω → E :=
  fun u ω => B u ω - ∫ v : Iic T in {v | v ≤ u}, U ω v ∂occupationTimeMeasure T

end PathLaws

end
