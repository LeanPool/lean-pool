/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.Environment
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.Normalization
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.Reference
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.Tilt
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.Truncation
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.Weight

/-! # Integral domain -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOneLevel

/-- Integrability of the one-level weights for all positions, levels, cutoffs, and tilts. -/
noncomputable def integralDomain (β : PositiveReal) (B : Environment) : Prop :=
  ∀ (x : ℝ) (k : Fin 2) (R : Truncation) (ℓ : Tilt β),
    Integrable (weight β B x k R ℓ) (reference β k) ∧
      0 < normalization β k * ∫ γ, weight β B x k R ℓ γ ∂reference β k

end PathLaws.StationaryOneLevel

end
