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
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.FourPoint

/-! # Pairing integrand -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOneLevel

/-- The difference of potential values integrated against the paired jump coordinates. -/
noncomputable def pairingIntegrand (ψ : ℝ → ℝ) (k : Fin 2) (x y : ℝ) (ηγ : ℝ × ℝ) : ℝ :=
  (if k = 0 then fourPoint ψ x y ηγ.1 ηγ.2 else 0) +
    ψ (y + ηγ.1 - x - ηγ.2) + ψ (x + ηγ.2)

end PathLaws.StationaryOneLevel

end
