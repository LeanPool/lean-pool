/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Perm.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.MapDefs

/-!
# Transport of the separating permutations property
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM

/-- The statement that the separating permutations property transfers along maps of sheets. -/
class HasPerm.MapService : Prop where
  transfer {C D : Sheet} [C.Ab] [C.Length] [C.Complete] [D.Ab] [D.Length] [D.Complete]
      (F : C.Map D) [F.Total] [F.PP] [F.LengthPreserving] :
    HasPerm C → HasPerm D

end OAI.NumberTheory.BSD.RADCOM
