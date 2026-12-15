/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module
public import LeanPool.BealConjecture.Klein.Theory
public import LeanPool.BealConjecture.Klein.Physical
import LeanPool.BealConjecture.Klein.GeometryLift
import LeanPool.BealConjecture.Klein.GeometrySaturation
import LeanPool.BealConjecture.Klein.RealGeometry

/-!
## Lattice and geometry for the Klein argument

Part of the finite exclusion of (3,4,7).

* `RealGeometry` finds short vectors using only oriented basis changes.
* `Geometry/Chart`, `Geometry/Lift` implement the IVT construction.
* `Geometry/{Fibre,Val,LocalBound}` control physical coordinates at valuations of ℝ.
  We use an explicit Bézout identity in the chart, uniformly at all primes including 7
  by rescaling by a cube root of 7.
* `Geometry/ValInteger`, `Geometry/Canonical` give the canonical lattice lemma.
  Gamma is the 1/108-scaled lattice intersected with local physical lattices at 2 and 3
  (`Geo.gamma_iff`).
* `Geometry/Saturation` gives consequences of the mod-p saturation test.
-/

namespace OAI.NumberTheory.Beal.Klein

public instance geometryTheory : GeometryTheory where
  lift := Geo.lift
  short L h := by
    obtain ⟨U, hU, h1, h2⟩ := hermite L (by rw [Mat.det_of_vol h, delta_sq])
    exact ⟨U, hU, h1, fun hx => h2 (hx.trans (PhysicalTheory.upper _).1)⟩
  good := Geo.good
  obstruction := Geo.obstruction
  coords := Geo.coords

end OAI.NumberTheory.Beal.Klein
