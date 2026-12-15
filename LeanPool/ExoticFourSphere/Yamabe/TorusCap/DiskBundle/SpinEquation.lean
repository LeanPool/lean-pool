/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.Shift
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.TorusCharts
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.Equation
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.GaugeMoment

/-!
# Disk Bundle: Spin Equation
-/

namespace ExoticFourSphere


@[expose] public section
noncomputable section
namespace Yamabe.TorusCap.DiskBundle
open Yamabe.Manifolds Yamabe.Monopole
open scoped Yamabe.NormedInstances

/-- Ordinary equations on the cigar cap. -/
def equation (p : Slope) : Equation DiskBundle where
  solderForm := coframe p
  rotationConnection := alpha p
  prescription _ := Spinor.moment

theorem equation_theta (p : Slope) : (equation p).solderForm = coframe p := rfl

theorem equation_rx (p : Slope) (x : DiskBundle) :
    (equation p).prescription x = Spinor.moment := rfl

end Yamabe.TorusCap.DiskBundle

end

end

end ExoticFourSphere
