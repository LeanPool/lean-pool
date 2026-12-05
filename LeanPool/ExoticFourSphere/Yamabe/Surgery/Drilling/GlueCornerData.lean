/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Surgery.Drilling.CapChart
public import LeanPool.ExoticFourSphere.Yamabe.Surgery.TorusSurgery.OperationData
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.Tube

/-!
Change the old corner to the new one of multiplicity three.
-/

namespace ExoticFourSphere

@[expose] public noncomputable section

namespace Yamabe.Surgery.Drilling

open TorusCap

/-- Corner twist defined by `(w.1, w.2.1 + DiskBundle.arg w.1, w.2.2)`. -/
def cornerTwist (w : AmbientCapPoint) : AmbientCapPoint := (w.1, w.2.1 + DiskBundle.arg w.1, w.2.2)

/-- Longitude twist on the exceptional corner chart in adapted coordinates. -/
def cornerSurgery {X : Type} (r : ℝ) (c : AmbientCapPoint → X) : TorusSurgery X AmbientCapPoint
  where
  zone := {w | ‖w.1‖ < r}
  axis := {w | w.1 = 0}
  tube := c
  twist := cornerTwist

end Yamabe.Surgery.Drilling

end

end ExoticFourSphere
