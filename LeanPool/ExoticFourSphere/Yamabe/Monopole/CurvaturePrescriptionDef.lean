/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Monopole.AlmostKahlerAdaptedDef
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.ChiralAction
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinGaugeDuality
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.PrescriptionPullbackDef
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.CalibrationData

namespace OAI

/-! The calibrated curvature prescription associated to twisted almost-Kähler geometry. -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Yamabe.Monopole.TwistedAlmostKahler
open Manifolds

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coefficients prescription at weight h = H q, transported from adapted coordinates. -/
def prescription (k : Calibration.Coefficients) (t H : ℝ) (a : TwistedAlmostKahler E)
    (θ : E →L[ℝ] E4) : Spinor → DualityComponents GaugeAlgebra :=
  Prescription.rotate SpinGaugeGroup.pos SpinGaugeGroup.selfDual (a.adapt θ) (k.prescription t (H * a.q))

end Yamabe.Monopole.TwistedAlmostKahler

end

end OAI
