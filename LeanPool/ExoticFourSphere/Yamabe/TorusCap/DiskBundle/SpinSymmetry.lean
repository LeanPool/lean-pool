/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinGauge
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.Basic
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundleSpinAxialSymmetry

/-!
# Disk Bundle: Spin Symmetry
-/

namespace ExoticFourSphere


@[expose] public section
noncomputable section
namespace Yamabe.TorusCap.DiskBundle
open Yamabe.Manifolds Yamabe.Monopole

/-- Reference stabilizer gauge extended over the whole cap. -/
def sym (t : TorusAngles) (k : GaugeGroup) : DiskBundle → SpinGaugeGroup :=
  fun x => SpinGaugeGroup.gauge (axialSymmetry t k (firstAngle x))

end Yamabe.TorusCap.DiskBundle

end

end

end ExoticFourSphere
