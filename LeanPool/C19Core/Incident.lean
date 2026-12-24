/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import LeanPool.C19Core.Stationarity
public import LeanPool.C19Core.OrbitTools

/-! # Native incident energy and site evolution -/

@[expose] public section

namespace LeanEinstein.Stage1
noncomputable section
open BigOperators Filter Topology Set V37Substrate
open Stage1Native.SharedAction (CubicSite infiniteGeometry)
/-- The site potential differentiated in the infinite-lattice existence proofs consists
precisely of the onsite term and the two directed copies of each incident V3.7 bond. -/
theorem incident_is_native (q : State CubicSite) (i : CubicSite) (p c : C3) :
    FlatClock.incident 19 q i p c = incidentPotential infiniteGeometry q i p c := by
  rw [incident_expansion]
  unfold FlatClock.incident springSourceSitePotential cubeTraceSitePotential
    chiSpatialIncidentEnergy FlatClock.well onsite radialWell chi0
  ring

/-- The site Euler equation holds on every consecutive triple of layers. -/
def FreelyEvolves (h : ℝ) (q : ℕ → State CubicSite) :=
  ∀ n, EulerStepForSitePotential (incidentPotential infiniteGeometry) 1 h
    (q n) (q (n+1)) (q (n+2))

end
end LeanEinstein.Stage1

namespace LeanEinstein.Stage2

/-- Site of the infinite cubic lattice. -/
abbrev Site := FlatClock.Site

end LeanEinstein.Stage2
