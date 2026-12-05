/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Surgery.TorusSurgery.OperationData
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.TorusCharts
public import LeanPool.ExoticFourSphere.Yamabe.Surgery.ArcTorus.MeridianTwist

/-!
# Arc Torus: Twist Replacement Data
-/

namespace ExoticFourSphere

public section

namespace Yamabe.Surgery.ArcTorus

/-- TorusSurgery replacing a tube around the ear torus. -/
@[expose] noncomputable def replacement {X : Type} (w : ℝ) (e : Coord → X) :
    TorusSurgery X Coord where
  zone := tubeDomain w
  axis := ArcTorus.axis
  tube := e
  twist := MeridianTwist.twist w

end Yamabe.Surgery.ArcTorus

end

end ExoticFourSphere
