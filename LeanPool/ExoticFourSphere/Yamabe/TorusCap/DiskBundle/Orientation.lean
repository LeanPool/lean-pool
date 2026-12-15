/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.Coframe
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.TorusCharts
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Orientation.Standard

/-!
# Disk Bundle: Orientation
-/

namespace ExoticFourSphere

@[expose] public noncomputable section
namespace Yamabe.TorusCap.DiskBundle

open Fredholm Manifolds

/-- Negative product orientation, from the fixed negative frame std. -/
def orientation : LinearOrientation Vec :=
    (LinearOrientation.cmap std.toContinuousLinearMap).symm
      (LinearOrientation.coordinateOrientation 4)

/-- Sends `_` to `orientation`. -/
def orient : Orientation DiskBundle := fun _ => orientation

/-- Sends `_` to `orientation`. -/
def orientAmbient : Orientation (ℂ × CoreTorus) := fun _ => orientation

end Yamabe.TorusCap.DiskBundle

end

end ExoticFourSphere
