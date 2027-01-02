/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.SepCat
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.MapDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Defs.Consequences

/-!
# Transport of categorical separation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep

open Sheet

open Filter

/-- Has a witness to this request. -/
abbrev Has (r : Request) (C : Sheet) [C.Length] : Prop :=
  ∃ (A : C.Ob) (x : r.ix → C.Cut), CatMeets r A x

/-- The statement that separation requests transfer along suitable length-preserving maps of sheets.
-/
class Transfer : Prop where
  map {C D : Sheet} [C.Length] [D.Length] (F : C.Map D)
    [F.Total] [F.PP] [F.LengthPreserving] {r : Request} :
    Nonempty (C.Linear ℚ) → Nonempty (D.Linear ℚ) → Has r C → Has r D

/-- The statement that separation requests pass to ultraproducts of sheets. -/
class UPTransfer : Prop where
  up {ι : Type*} [Small.{1} ι] (U : Ultrafilter ι)
    (C : ι → Sheet) [∀ i, (C i).Length] {r : Request} :
    (∀ i, Nonempty ((C i).Linear ℚ)) →
    (∀ᶠ i in (U : Filter ι), Has r (C i)) →
    Nonempty ((UP U C).Linear ℚ) →
    Has r (UP U C)

end OAI.NumberTheory.BSD.RADCOM.Sep
