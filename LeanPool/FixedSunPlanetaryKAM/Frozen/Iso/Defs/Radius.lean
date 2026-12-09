/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Defs.TorsionAverage
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Defs.InvarianceError
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Defs.IsDiophantine
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Defs.IsPrimaryOnStrip
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Defs.IsRealOnReals
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Defs.ActionNbhd
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Defs.FrequencyMap
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Defs.RealHamiltonian
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Defs.HamiltonianVectorField
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Iso.Defs.RadiusSq

/-!
# Frozen definition `KAM.Iso.radius`

Owner-approved on 2026-10-27 (decision D20). This file is frozen: it is hashed in
`manifest/frozen-anchors.json`; any change needs an owner-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace KAM.Iso

/-- Physical Euclidean radius. The radicand is a sum of squares, hence nonnegative. -/
def radius (q : Fin 2 → ℝ) : ℝ := Real.sqrt (radiusSq q)

end KAM.Iso

end
