/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinGauge

namespace OAI

set_option autoImplicit false

/-! Equatorial clutch functions in `Sp1` coordinates. -/

@[expose] public section
noncomputable section

namespace Yamabe.Clutching

open Monopole

/-- Simple-factor powers with signs chosen so the charge is n.
The circle component is trivial. -/
def clutchLift (n : Fin 3 → ℤ) (q : Sp1) : CoveringGaugeGroup :=
  CoveringGaugeGroup.mk (fun i => q ^ (-(n i))) 1

/-- Combined-bundle transition, including the spin transition `(q,q⁻¹)`. -/
def combinedClutch (n : Fin 3 → ℤ) (q : Sp1) : SpinGaugeGroup :=
  SpinGaugeGroup.proj ((q, q⁻¹), GaugeGroup.proj (clutchLift n q))

end Yamabe.Clutching

end

end

end OAI
