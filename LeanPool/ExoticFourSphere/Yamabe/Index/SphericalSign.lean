/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Index.FramedPositivity
public import LeanPool.ExoticFourSphere.Yamabe.RoundSphere.Spherical
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.MeasuredManifold
import LeanPool.ExoticFourSphere.Yamabe.RoundSphere.SphereTopology
import LeanPool.ExoticFourSphere.Yamabe.RoundSphere.PuncturedFrames
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.BumpExistence
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.HalfSpace
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.LocalContractions
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.Basic

namespace OAI

/-!
# Gauge signature triviality on a spherical base
-/

set_option autoImplicit false

namespace Yamabe.Index.GaugeSign
open Manifolds Monopole RoundSphere
open scoped Yamabe.NormedInstances

venue X E4
variable [Boundaryless X]

omit [MeasurableSpace X] [BorelSpace X] in
/-- A gauge has positive sign under every sign character of the symbol symmetry group. -/
public theorem chi_gaugeAutomorphism_eq_one_of_spherical
    {B : Bundle X SpinGaugeGroup} (hs : DiffeomorphicSphere X) (hB : B.Regular ⊤)
    {u : X → SpinGaugeGroup} (hu : B.Gauge B ⊤ u) (χ : SymbolAutomorphisms B →* ℤˣ) :
    χ (gaugeAutomorphism hu) = 1 := by
  have := hs.nontrivial
  have := hs.simplyConnectedSpace
  have := HasBoundaryCharts.stronglyLocallyContractibleSpace X ⊤
  exact chi_gaugeAutomorphism_eq_one_of_frames (fun x => hs.frame_compl x hB.regularOn) hu χ

end Yamabe.Index.GaugeSign

end OAI
