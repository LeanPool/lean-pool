/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.CountTransfer.Compatibility
public import LeanPool.ExoticFourSphere.Yamabe.Clutching.RelativeCharge
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.Space
import LeanPool.ExoticFourSphere.Yamabe.PairedFillings.Orientation
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundleGeometry.RadialIdentities
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.TorusOrientationLaws
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.FiniteProducts
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import LeanPool.ExoticFourSphere.Yamabe.Clutching.FillingCharge

/-!
# Count Transfer: Charge
-/

namespace ExoticFourSphere


namespace Yamabe.CountTransfer

open Manifolds Monopole TorusCap Clutching

/-- On a stage, a bundle glued from common exterior and cap has
charge the sum of relative charges. -/
public theorem Compatible.add_charge {s : CountTransfer} {p : Slope}
    {cap : FramedBundle DiskBundle Tor3 SpinGaugeGroup} {e : FramedBundle s.exterior Tor3
      SpinGaugeGroup}
    {B : Bundle (s.filling p) SpinGaugeGroup} {v : DiskBundle → SpinGaugeGroup}
    (ho : s.Compatible) (h : MarkedFillings.Fits (s.glue p) (s.rotationGluing p) cap e B v) :
    charge (s.orientation p) B.adjointGaugeBundle =
      MarkedFillings.relativeCharge s.exteriorCollar s.exteriorOrientation threeTorusOrientation e +
      MarkedFillings.relativeCharge (DiskBundle.tube p) DiskBundle.orient threeTorusOrientation
        cap := by
  rw [← ho.left_collar p, ← ho.right_collar]
  exact h.add_charge (by simp) (by simp) (by simp) (by simp)
    (ho.glue p) ho.exterior_oriented radial_identities.regular_orientation (ho.oriented p)
      regular_threeTorusOrientation (ho.fillings.pos p)

end Yamabe.CountTransfer

end ExoticFourSphere
