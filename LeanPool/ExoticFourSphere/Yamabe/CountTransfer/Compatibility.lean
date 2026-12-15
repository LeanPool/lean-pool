/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.CountTransfer.FramedEquations
public import LeanPool.ExoticFourSphere.Yamabe.PairedFillings.Compatibility
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.SpinEquation
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Solder.InducedOrientation
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Boundary.CollarEquations

/-! Compatibility of bundle gluings, orientations and equations on the collars. -/

@[expose] public section

noncomputable section

namespace ExoticFourSphere.Yamabe

open Manifolds TorusCap Monopole TorusCap.Boundary TorusCap.Boundary.Collar

/-- Bundle and equation compatibility on the two-filling stage.
Piece rotation bundles and equations match by restriction; collars
are standard in chosen frames. Nothing required of clamp here. -/
structure CountTransfer.Compatible (s : CountTransfer) : Prop extends fillings :
    PairedFillings.Compatible s.toPairedFillings where
  exteriorBundle : s.exteriorBundle.Compatible s.exteriorCollar
  rotationBundle (p : Slope) : (s.rotationBundle p).Compatible (s.glue p).tube
  rotation_gluing (p : Slope) : (s.rotationGluing p).Compatible (s.glue p)
  exterior_equation : s.exteriorEquation.RegularBackground s.exteriorBundle.bundle
  filling_equation (p : Slope) : (s.equation p).RegularBackground (s.rotationBundle p).bundle
  orientation_exterior : s.exteriorEquation.solderForm.orient = s.exteriorOrientation
  orientation_filling (p : Slope) : (s.equation p).solderForm.orient = s.orientation p
  exterior_product : StandardEquation s.exteriorCollar s.exteriorBundle s.exteriorEquation
  filling_product (p : Slope) : StandardEquation (s.glue p).tube (s.rotationBundle p) (s.equation p)
  equation_on_exterior (p : Slope) : Collar.leftEq (s.glue p) (s.rotationGluing p) (s.equation
    p) = s.exteriorEquation
  equation_on_cap (p : Slope) : Collar.rightEq (s.glue p) (s.rotationGluing p) (s.equation p)
    = DiskBundle.equation p

end ExoticFourSphere.Yamabe
