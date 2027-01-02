/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Label.SheetDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Maps.Link

/-! # Definitions for maps of labels -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

variable {C D : Sheet} [C.Length] [D.Length] [C.Ranked] [D.Ranked]
variable (F : C.Map D) {X : C.Ob} {Y : D.Ob}
variable {α : Type*} [MeasurableSpace α]

/-- The image of a label, when the sheet map is defined on X, say for length-preserving maps. -/
def label [Nonempty α] (L : Label X.End α) : Label (F.ob X).End α :=
  .pick (fun J ↦ ∀ s, J.proj s = F.arr (L.proj s)) (fun _ ↦ inferInstance)

variable {F}

/-- A link sends each event projector to the corresponding event projector. -/
structure Link.MapsLabel (l : F.Link) (L : Label X.End α) (M : Label Y.End α) : Prop where
  src : l.src = X
  tgt : l.tgt = Y
  proj (s) : l.arr l (L.proj s) = M.proj s

/-- Transport across a link (assuming l.src = X), say for length-preserving maps. -/
def Link.label (l : F.Link) [Nonempty α] (L : Label X.End α) : Label l.tgt.End α :=
  .pick (l.MapsLabel L) (fun _ ↦ inferInstance)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
