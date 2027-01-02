/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.LinkDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Endpoints of an ultraproduct link

Short notation for compatibility up to eventual equality.
-/

@[expose] public section
open Filter
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink

variable {ι : Type*} {U : Ultrafilter ι} [Small.{1} ι]
variable {C : ι → Sheet} [∀ i, (C i).Length] {D : Sheet}
variable {F : (UP U C).Map D} {l m n k : F.UPLink}
variable {x y : ∀ i, (C i).Ob} {X Y : D.Ob}

/-- The uplink has sources eventually equal to `x i` and target equal to `X`. -/
structure Endpoints (l : F.UPLink) (x : ∀ i, (C i).Ob) (X : D.Ob) : Prop where
  src : ∀ᶠ i in (U : Filter ι), l.src i = x i
  tgt : l.tgt = X

theorem endpoints (l : F.UPLink) : l.Endpoints l.src l.tgt :=
  ⟨.of_forall fun _ => rfl, rfl⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
