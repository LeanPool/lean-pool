/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Star.Link
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Star.Masked
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Actual.RoomGood
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! # Existence service for good rooms -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Room
open C09 Sheet

/-- The hypothesis that a linked masked weaver and sky with matrix laws yield a good room with the
rotor's action. -/
class Service : Prop where
  /-- A Kit realization system on the given arithmetic category. -/
  exists_room {W : Coh} [W.Core] [W.Scaled] {G : QGroup} (hG : G.Full)
      {a : ℕ} (R : Rotor W G) [R.Law] [R.HasTapes]
      (L : Weaver W G) [L.Masked] (S : Sky G a) [S.MatrixLaw] (h : L.Link R S) :
    ∃ r : Room W G a, r.Φ = R.action ∧ r.Good

end OAI.NumberTheory.BSD.RADCOM.C10.Room
