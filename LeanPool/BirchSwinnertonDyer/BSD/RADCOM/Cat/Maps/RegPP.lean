/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Maps.Exact

/-!
# Alias for canonicalPP
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

/-- The canonical cut-preserving (`PP`) structure on a map from a regular sheet that is `MidExact`
and `ClosedSub`. -/
abbrev regPP {C D : Sheet} [C.Reg]
    (F : C.Map D) [F.MidExact] [F.ClosedSub] : F.PP :=
  F.canonicalPP

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
