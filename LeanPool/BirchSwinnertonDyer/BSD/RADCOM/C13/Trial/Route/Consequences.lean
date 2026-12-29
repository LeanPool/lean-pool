/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Trial
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.BankTask
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Trial.Route
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Bank.Proof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Trial.Geometry
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Trial.Numeric
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Trial.Shipping

/-! # Consequences of `Geometry`, `Shipping` -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Trial
open Translation Mix Cones Cube

instance finish : AxisFinish := by
  constructor
  intro T _ _ _ W D _ _ _ _ _ _ Ps _ _ _ G i _ Q R K n M _ _ _ k
  obtain ⟨C, hp, hC⟩ := Numeric.conclude (Ps := Ps) M k
  refine ⟨C, hp, ?_⟩
  intro j o d v V Q' s stock w wp t
  obtain ⟨balance, q, model, hq⟩ :=
    OpenBank.exists_opened i Q R K M j o v V Q' s stock
  obtain ⟨b, opened⟩ := hq wp t
  refine ⟨b, opened.vertical, ?_⟩
  intro p posts A Ap
  let r := Route.mk T W D Ps G i Q R K n M j o d v V Q' s p q w A t b
    wp Ap stock posts model balance opened
  exact hC (fun _ hp => stock.good hp) stock.pos posts.spread model.full model.retro
    wp Ap (Geometry.law r) (Shipping.freight r)

end OAI.NumberTheory.BSD.RADCOM.C13.Trial
