/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import LeanPool.FixedSunPlanetaryKAM.Weighted.Projections
public import LeanPool.FixedSunPlanetaryKAM.Weighted.Parametric
public import LeanPool.FixedSunPlanetaryKAM.Planetary.WeakMeasure.Basic
public import LeanPool.FixedSunPlanetaryKAM.Planetary.Poincare.Product
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Planetary.Defs.CircularTube
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Planetary.Defs.SecularAverage
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Planetary.Defs.IsPhysicalTorus

/-!
# Preparation conventions (`bpP:p11:sec-conv#data`)

The conventions node of the finite preparation introduces no new definition: it is carried by the
existing `Weighted` domains and norms, the frozen `Phase`, `complexStrip`, `actionNbhd`,
`IsDiophantine`, `IsPhysicalTorus`, `circularTube` and `secularAverage`, and by the weak-measure
carriers `P11Vec`, `P11CVec`, `P11Phase`, `P11Family` of `WeakMeasure.Basic`. This module is the
import facade for the preparation modules (`Working`, `BasePoint`); no alias is introduced.
-/

@[expose] public noncomputable section

end
