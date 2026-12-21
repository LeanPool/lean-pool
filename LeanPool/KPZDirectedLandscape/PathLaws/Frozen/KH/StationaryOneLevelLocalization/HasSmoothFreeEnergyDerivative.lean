/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.Model
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.ZeroTilt
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothWeight

/-! # Has smooth free energy derivative -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

def has_smooth_free_energy_derivative {β : PositiveReal} {φ : ℝ → ℝ} (M : Model β φ)
    (ε : PositiveReal) (χ : ℝ → ℝ) (a v : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, HasDerivAt f v a ∧ ∀ᶠ u in 𝓝 a,
    IntegrableOn (smoothWeight M ε χ u (zeroTilt β)) (Ioi 0) ∧
    0 < (∫ t in Ioi 0, smoothWeight M ε χ u (zeroTilt β) t) ∧
    f u = β.val⁻¹ * Real.log (∫ t in Ioi 0, smoothWeight M ε χ u (zeroTilt β) t)

end PathLaws.StationaryOneLevel

end
