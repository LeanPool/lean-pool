/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.PairedFillings.TorusBoundary
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Tube.Gluing
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Tube.Covers
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Tube.CollarOrientation
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.TorusOrientation
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.Tube
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.Orientation

/-! Conditions on the collar gluings and orientations of the paired fillings. -/

@[expose] public section

noncomputable section

namespace ExoticFourSphere.Yamabe

open Manifolds TorusCap

/-- Validity of a two-filling stage (topological part). The gluing agrees
exactly on the prescribed collars and gives oriented smooth excision. -/
structure PairedFillings.Compatible (a : PairedFillings) : Prop where
  exterior_oriented : a.exteriorOrientation.Regular
  oriented (p : Slope) : (a.orientation p).Regular
  exterior_collar : a.exteriorCollar.Regular
  covers : a.exteriorCollar.Covers
  side : a.exteriorCollar.side = .neg
  width : a.exteriorCollar.width = 1/4
  glue (p : Slope) : (a.glue p).Regular
  left_collar (p : Slope) : (a.glue p).leftTube = a.exteriorCollar
  right_collar (p : Slope) : (a.glue p).rightTube = DiskBundle.tube p
  left (p : Slope) : a.exteriorOrientation.PreservesOrientation (a.orientation p) (a.glue p).left
  right (p : Slope) : DiskBundle.orient.PreservesOrientation (a.orientation p) (a.glue p).right
  positive_exterior_collar : a.exteriorCollar.Oriented a.exteriorOrientation threeTorusOrientation
  positive_filling_collar (p : Slope) : (a.glue p).tube.Oriented (a.orientation p)
    threeTorusOrientation

end ExoticFourSphere.Yamabe
