/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.CountTransfer.Compatibility
public import LeanPool.ExoticFourSphere.Yamabe.CountTransfer.Matching
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Boundary.CollarEquations

/-!
Compatibility of a sector fit with Collar equation data.
-/

namespace ExoticFourSphere

public section
noncomputable section

namespace Yamabe.CountTransfer
open Yamabe.Manifolds Yamabe.TorusCap Yamabe.Monopole Yamabe.TorusCap.Boundary

variable
  {s : CountTransfer} {p : Slope} {t : TorusAngles} {e : FramedBundle s.exterior Tor3
    SpinGaugeGroup}
  {B : Bundle (s.filling p) SpinGaugeGroup} {v : DiskBundle → SpinGaugeGroup}
  {u : s.exterior → SpinGaugeGroup} {fr : ℝ × Tor3 → SpinGaugeGroup}

/-- The closed equation on fitted glue has all prescribed collar properties. -/
theorem Matching.glueReady (hf : s.Matching p t e B v u fr) (hs : s.Compatible) :
    Collar.GluingCompatible (s.glue p) (s.bundleGluing p t e B v u fr) (s.equation p) := by
  have hrot : (s.bundleGluing p t e B v u fr).whole.rotationBundle = s.rotationBundle p :=
    congrArg BundleGluing.whole hf.rot
  refine ⟨hs.glue p, hf.compatible, ?_, ?_⟩
  · rw [← FramedBundle.bundle_rotationBundle, hrot]
    exact hs.filling_equation p
  · rw [hrot]
    exact hs.filling_product p

/-- Restriction at a fit recovers the exterior equation. -/
theorem Matching.leftEq (hf : s.Matching p t e B v u fr) (hs : s.Compatible) :
    Collar.leftEq (s.glue p) (s.bundleGluing p t e B v u fr).rotationBundle (s.equation p)
      = s.exteriorEquation := by
  have hrot : (s.bundleGluing p t e B v u fr).rotationBundle = s.rotationGluing p := hf.rot
  rw [hrot]
  exact hs.equation_on_exterior p

/-- Restriction at a fit recovers the cap equation. -/
theorem Matching.rightEq (hf : s.Matching p t e B v u fr) (hs : s.Compatible) :
    Collar.rightEq (s.glue p) (s.bundleGluing p t e B v u fr).rotationBundle (s.equation p)
      = DiskBundle.equation p := by
  have hrot : (s.bundleGluing p t e B v u fr).rotationBundle = s.rotationGluing p := hf.rot
  rw [hrot]
  exact hs.equation_on_cap p

end Yamabe.CountTransfer

end

end

end ExoticFourSphere
