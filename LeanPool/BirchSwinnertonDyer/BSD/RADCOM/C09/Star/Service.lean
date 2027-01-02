/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Star.Masked
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Star.Link
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Energy.Statement
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.Defs

/-! # Existence of masked weaver links to basic skies -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C09.Weaver

/-- The hypothesis that each admissible rotor has a masked weaver linked to it and to a basic sky.
-/
class Service : Prop where
  exists_link {W : Coh} [W.Core] [W.Scaled] [W.Dense] [W.Trimmed] [W.Monster]
      {G : QGroup} (hG : G.Full)
      (R : Rotor W G) [R.Law] [R.HasTapes]
      {a : ℕ} (ha : 0 < a) (hb : Energy.PacketBound a R.price.cost) :
    ∃ (L : Weaver W G) (S : Sky G a), L.Link R S ∧ L.Masked ∧ S.Basic

end OAI.NumberTheory.BSD.RADCOM.C09.Weaver
