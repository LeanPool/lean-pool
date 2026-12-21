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
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.Model
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.PairingIntegrand
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.ReplicaMeasure

/-! # Pairing kernel -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOneLevel

/-- The paired jump expectation of the level-dependent interaction integrand. -/
noncomputable def pairingKernel {β : PositiveReal} {φ : ℝ → ℝ} (M : Model β φ) (ε : ℝ≥0) (k : Fin 2)
  (x y : ℝ)
    (ψ : {ψ : ℝ → ℝ //
      Integrable (pairingIntegrand ψ k x y) (replicaMeasure M ε k x y)}) : ℝ :=
  ∫ ηγ, pairingIntegrand ψ.val k x y ηγ ∂replicaMeasure M ε k x y

end PathLaws.StationaryOneLevel

end
