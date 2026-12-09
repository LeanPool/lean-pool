/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import LeanPool.FixedSunPlanetaryKAM.Frozen.Planetary.Defs.MovingHamiltonian
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Planetary.Defs.BarycentricPositions
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Planetary.Defs.BarycentricVelocities
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Planetary.Defs.ActualMasses
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Planetary.Defs.PairBounds
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Planetary.Defs.NoCollision
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Planetary.Defs.SecularAverage
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Planetary.Defs.Fast
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Planetary.Defs.Slow
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Planetary.Defs.OscillatorAction
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Iso.Defs.IsHamiltonianSolutionOn

/-!
# Frozen definition `KAM.Planetary.keplerEccVector`

Owner-approved on 2026-10-27 (decision D25). This file is frozen: it is hashed in
`manifest/frozen-anchors.json`; any change needs an owner-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators

namespace KAM.Planetary

/-- Laplace--Runge--Lenz eccentricity vector for LP17 (7), no inverse-angle choice. -/
def keplerEccVector {n : ℕ} (m : Fin n → ℝ) (z : Phase (n * 2))
    (i : Fin n) : Fin 2 → ℝ :=
  let q := bodyVector z.1 i
  let p := bodyVector z.2 i
  (planeSq p / m i ^ 2 - 1 / planeLength q) • q -
    (planeDot q p / m i ^ 2) • p

end KAM.Planetary

end
