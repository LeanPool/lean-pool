/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Maps.Defs

/-! # Iso lifting property (definition) -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

variable {C D : Sheet}

/-- Every isomorphism starting at the image of an object lifts to an
isomorphism starting at that object, mapping to the given one literally.
For use with total maps. -/
class IsoFib (F : C.Map D) : Prop where
  lift {X : C.Ob} {f : D.Arr} : f.src = F.ob X → f.Iso →
    ∃ g : C.Arr, g.src = X ∧ g.Iso ∧ F.arr g = f

theorem lift_iso (F : C.Map D) [F.IsoFib] {X : C.Ob} {f : D.Arr}
    (s : f.src = F.ob X) (i : f.Iso) :
    ∃ g : C.Arr, g.src = X ∧ g.Iso ∧ F.arr g = f :=
  IsoFib.lift s i

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
