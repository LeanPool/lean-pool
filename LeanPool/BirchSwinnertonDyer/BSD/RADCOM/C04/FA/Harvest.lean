/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.FA.Pace
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.FA.Ripe
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.FA.Relay
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Recovery.Hamper

/-! # Harvesting recovery systems -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA

/-- Second-side ingredients for one curve. -/
structure Orchard (V : Coh) [V.Zonal] (P : GoodSet) (E : Curve) where
  /-- The tariff for the curve `E`. -/
  T : Tariff E
  valid : T.Valid
  good {p} : p ∈ P → E.PGood p
  /-- The ultrafilter on plans. -/
  U : Ultrafilter Plan
  pace : Pace P U
  /-- The second-side ambient for each plan. -/
  B : Plan → Bay
  /-- The diagram of `E` in the lattice of each ambient. -/
  D : ∀ i, Diagram E (B i).L
  ripe (i) : (D i).Ripe i.t (B i).cost (B i).δ T
  /-- The relay from the ambients along `U` into `V`. -/
  R : Relay U B V

/-- Every suitable orchard yields a recovery hamper carrying a family of constant `o.T.C`. -/
class Harvest : Prop where
  harvest {V : Coh} [V.Zonal] [V.FormComplete] [V.TorComplete] [V.Scaled]
    {P : GoodSet} [V.RRegular P] {E : Curve} (o : Orchard V P E) :
    ∃ H : Recovery.Hamper V P E, H.Family o.T.C

end OAI.NumberTheory.BSD.RADCOM.C04.FA
