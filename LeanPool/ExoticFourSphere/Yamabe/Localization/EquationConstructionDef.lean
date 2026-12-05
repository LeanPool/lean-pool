/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Localization.GeometricBounds
public import LeanPool.ExoticFourSphere.Yamabe.Localization.CalibrationConstants
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.BackgroundDefs
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.OrdinaryEquation
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinCorrectionDef
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.CurvaturePrescriptionDef
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Solder.InducedOrientation

/-!
# Equation synthesis
-/

namespace ExoticFourSphere

@[expose] public noncomputable section

open Set Filter Topology

namespace Yamabe.Localization

open Manifolds Monopole
open scoped Yamabe.NormedInstances

namespace HybridGeometry
venues X E

/-- Hybrid equation. The connection interpolates between ordinary and twisted almost-Kähler
connections; the curvature prescription interpolates similarly. -/
def equation (b : HybridGeometry X) (P : Bundle X SO4) (θ : Solder X E4) (B t : ℝ)
  : Equation X where
  solderForm := θ
  rotationConnection := fun x => Solder.leviCivita P θ x + b.equationCutoff x •
    TwistedAlmostKahler.adjust (b.kahlerData x) (θ x)
  prescription := fun x v =>
    (1 - b.equationCutoff x) • (Equation.ordinary P θ).prescription x v +
    b.equationCutoff x • TwistedAlmostKahler.prescription Calibration.coefficients t
      (weightFactor B) (b.kahlerData x) (θ x) v

/-- Synthesis relation between the geometry and the equation.
`P.RegularBackground`, `b.RegularBackground` are separate hypotheses. -/
structure AssociatedEquation (b : HybridGeometry X) (o : Orientation X) (P : Bundle X SO4)
    (q : Equation X) (B t : ℝ) : Prop where
  good : q.RegularBackground P
  orient : q.solderForm.orient = o
  metric : q.metric = b.g
  equation : q = b.equation P q.solderForm B t

end HybridGeometry
end Yamabe.Localization

end

end ExoticFourSphere
