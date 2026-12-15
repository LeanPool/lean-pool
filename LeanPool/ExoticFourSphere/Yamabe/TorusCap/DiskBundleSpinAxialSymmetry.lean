/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.TorusLift
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.GaugeQuotients
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.TorusQuotient

/-!
# Torus Cap: Disk Bundle Spin Axial Symmetry
-/

namespace ExoticFourSphere


@[expose] public section
noncomputable section
namespace Yamabe.TorusCap
open Yamabe.Manifolds Yamabe.Monopole

/-- Gauge parallel transport along the axial line. -/
def axialTransport (t : TorusAngles) (s : ℝ) : GaugeGroup :=
  GaugeGroup.proj0 (DiagonalTorus.lift (TorusAngles.diag (s • t)))

/-- Axial stabilizer gauge, if k commutes with period holonomy. -/
def axialSymmetry (t : TorusAngles) (k : GaugeGroup) (a : UnitAddCircle) : GaugeGroup :=
  axialTransport t (circleLog a) * k * (axialTransport t (circleLog a))⁻¹

end Yamabe.TorusCap

end

end

end ExoticFourSphere
