/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Wing.Rotor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.Law

/-! # Rotor service -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10

/-- The hypothesis that every lawful kit satisfies the rotor law. -/
class RotorService : Prop where
  out (s : Kit) [s.Law] : s.RotorLaw

end OAI.NumberTheory.BSD.RADCOM.C10
