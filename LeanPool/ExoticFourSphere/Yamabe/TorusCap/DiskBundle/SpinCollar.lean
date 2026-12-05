/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.SpinFrame
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundleSpinAxialSymmetry
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinCore

/-!
# Disk Bundle: Spin Collar
-/

namespace ExoticFourSphere


@[expose] public section
noncomputable section
namespace Yamabe.TorusCap.DiskBundle
open Yamabe.Manifolds Yamabe.Monopole

/-- Lift of unit-turn 01 rotation through `E4.quat`. -/
def spin01 (s : ℝ) : Spin4 :=
  let q := Sp1.diag (Circle.exp (Real.pi * s))
  (q⁻¹, q)

/-- Lift the slope-dependent constant rotation. -/
def spin12 (p : Slope) : Spin4 :=
  Spin4.pick (rot p)

/-- Change of combined frame collar → global. The SO part is the mandated
solder rotation. The gauge half compensates its meridional spin monodromy,
provided `DiagonalTorus.gauge t.diag ^ p.nat = GaugeGroup.z`. -/
def collar (p : Slope) (t : TorusAngles) (y : UnitAddCircle) : SpinGaugeGroup :=
  SpinGaugeGroup.proj0 (spin01 (circleLog y) * spin12 p, axialTransport t (p.nat * (circleLog y)))

/-- Combined frame data on the cigar. -/
abbrev framedSpinBundle (p : Slope) (t : TorusAngles) : FramedBundle DiskBundle Tor3
  SpinGaugeGroup :=
  ⟨1, fun z => collar p t (z.2 1)⟩

end Yamabe.TorusCap.DiskBundle

end

end

end ExoticFourSphere
