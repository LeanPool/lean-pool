/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.CountTransfer.Compatibility
public import LeanPool.ExoticFourSphere.Yamabe.Localization.ClosedPathConditions
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Marking.Neighborhood
public import LeanPool.ExoticFourSphere.Yamabe.CountTransfer.Holonomy
public import LeanPool.ExoticFourSphere.Yamabe.Localization.ExteriorConditions
public import LeanPool.ExoticFourSphere.Yamabe.Localization.SeamRestrictionConditions
public import LeanPool.ExoticFourSphere.Yamabe.RoundSphere.Spherical

/-! The localization and isolation hypotheses for transferring the count. -/

@[expose] public section

noncomputable section

namespace ExoticFourSphere.Yamabe

open Manifolds TorusCap Monopole TorusCap.Marking Localization.Closed Localization.Seam
  RoundSphere Filter
open scoped Topology

/-- Inputs to the cap count-transfer theorem, besides sphericality.
Opening supplies calibration and island continuation on the old
filling; EndpointConditions ensures isolation properties on the new one; HolonomyBound
controls cap marking of solutions; ExteriorConditions controls exterior boundary
problems; RestrictionEstimates gets closed solutions into the guard.
ρ is a small guard radius, ε a tolerance. -/
structure CountTransfer.Hypotheses (s : CountTransfer) (ρ ε : ℝ) : Prop extends compatible :
    CountTransfer.Compatible s where
  opening : Nonempty (Opening (s.orientation .old) (s.rotationBundle .old).bundle
    (s.glue .old).right (s.capGauge .old) (s.equation .old))
  endpoint : EndpointConditions (s.orientation .new) (s.rotationBundle .new).bundle (s.equation
    .new)
  holonomy : s.HolonomyBound
  exterior : ExteriorConditions s ρ ε
  restriction : RestrictionEstimates s ρ

/-- Availability of calibrated two-filling stages for the count transfer
on a fixed new filling. Spaces and equations can vary with the
small parameters; cap models are fixed. This proposition connects the
geometric construction to the
cap theorem. -/
def CountTransfer.AdmitsTransfer (X : MeasuredManifold.{0} (Rn 4)) : Prop :=
  ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∃ s : CountTransfer, s.Hypotheses ρ ε ∧ s.filling .new = X

end ExoticFourSphere.Yamabe
