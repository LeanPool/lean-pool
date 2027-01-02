/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.EI.Defs

/-! Interface to the optimizer theory for the swing. -/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Energy

variable {B : Energy.Blocks} {v : Dims B}
universe u

/-- For every positive definite test and flag, the unit charge has an admissible full optimizer with
optimal cuts. -/
def Optimizes {L : Type*} [RankLat L] (d : Deg L (Form v)) : Prop :=
  ∀ (D : Form v), D.PD → ∀ f : F L,
    let g := (d.test D).charge f 1
    d.Adm g.opt ∧ g.Full ∧ ∀ t, g.Opt t (cut g.opt t)

/-- The statement that every degree with an energy system optimizes. -/
class EnergyInput : Prop where
  optimizes {B : Energy.Blocks} {v : Dims B} {L : Type u} [RankLat L]
      {d : Deg L (Form v)} : d.ESystem → Optimizes d

end OAI.NumberTheory.BSD.RADCOM.Orchard
