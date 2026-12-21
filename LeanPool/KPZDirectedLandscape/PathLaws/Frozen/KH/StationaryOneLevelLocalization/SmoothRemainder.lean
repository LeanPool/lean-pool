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
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothCutoff
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothWeight
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothZ

/-! # Smooth remainder -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel

/-- The remainder in the smooth-cutoff free-energy derivative formula. -/
noncomputable def smoothRemainder {β : PositiveReal} {φ : ℝ → ℝ} {M : Model β φ}
    {ε : PositiveReal} {A : ℝ≥0} (χ : SmoothCutoff M ε A) (a : Icc (-(A : ℝ)) A) : ℝ :=
  (β.val * smoothZ χ a (zeroTilt β))⁻¹ * ∫ t in Ioi 0,
    deriv χ.val (a + t) * smoothWeight M ε (fun _ => 1) a (zeroTilt β) t

end PathLaws.StationaryOneLevel

end
