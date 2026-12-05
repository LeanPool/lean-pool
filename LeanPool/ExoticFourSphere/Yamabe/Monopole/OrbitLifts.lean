/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.OrbitGrade
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.GaugeCoveringGroup

/-! Gauge lifts compensating circle and conjugation. -/

namespace ExoticFourSphere

@[expose] public noncomputable section

namespace Yamabe.Monopole.CalibratedOrbit

/-- Diagonal lift with exponent vector given by grade. -/
def phaseLift (i : CalibratedOrbit) (z : Circle) : CoveringGaugeGroup :=
  match i with
  | regularOrbit => CoveringGaugeGroup.mk (fun _ => Sp1.diag z) 1
  | plus => CoveringGaugeGroup.mk ![1,Sp1.diag z,1] z⁻¹
  | minus => CoveringGaugeGroup.mk ![1,Sp1.diag z,1] z

/-- Off-diagonal lift acting like j (at the reversed tag). -/
def jLift : CalibratedOrbit → CoveringGaugeGroup
  | regularOrbit => CoveringGaugeGroup.mk ![Sp1.j,Sp1.k,-Sp1.k] 1
  | _ => CoveringGaugeGroup.mk (fun _ => -Sp1.j) 1

end Yamabe.Monopole.CalibratedOrbit
end

end ExoticFourSphere
