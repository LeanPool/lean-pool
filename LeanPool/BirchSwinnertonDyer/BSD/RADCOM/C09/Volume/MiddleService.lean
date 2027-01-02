/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Volume.MiddleLaw

/-! # Service class for the middle volume inequalities -/

namespace OAI.NumberTheory.BSD.RADCOM.C09.Sky

/-- Centered volume projection laws from the basic centered laws. -/
public class MiddleService : Prop where
  proveMiddle {G : QGroup} {a : ℕ} (S : Sky G a) [S.BaseLaw] : S.MiddleLaw

end OAI.NumberTheory.BSD.RADCOM.C09.Sky
