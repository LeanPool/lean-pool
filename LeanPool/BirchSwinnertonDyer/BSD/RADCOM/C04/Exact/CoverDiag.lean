/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Diag
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.Cover
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Diagram.Map
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! # Diagonal cover of diagrams -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.Diag
open Sheet

variable {ι : Type*} [Small.{1} ι]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh}
variable {L : Ultra U W V}

variable [∀ i, (W i).Strict] [V.Strict]
variable {Z : Coh} [Z.Strict] {F : ∀ i, Z.Strong (W i)}
variable (D : L.Diag F)

/-- The binding of the images of a bundle `A` under the diagonal family, given by `D.blink`. -/
def bind {A} (h : Z.Bundle A) :
    L.BBind (fun i => (F i).c.ob A) (D.c.ob A) :=
  .ofLink (D.blink h) rfl rfl (funext fun i => ((F i).eta_ob A).symm)

@[simp] theorem link_bind {A} (h : Z.Bundle A) : (D.bind h).link = D.blink h :=
  BBind.link_ofLink ..

variable {N : Net} {X : Z.C.Table N}

/-- The diagonal cover of the image tables of a valid diagram of bundles. -/
def cover (hx : X.Valid) (h : ∀ j, Z.Bundle (X.obj j)) :
    L.Cover (fun i => (F i).c.table X) (D.c.table X) where
  bind j := D.bind (h j)
  edge e := by
    change (D.bind (h (N.src e))).link.Arr (D.bind (h (N.tgt e))).link _ _
    simp only [link_bind]
    exact D.blink_arr _ _ (hx e)

@[simp] theorem pt_cover (hx : X.Valid) (h : ∀ j, Z.Bundle (X.obj j)) (j) :
    (D.cover hx h).pt j = D.blink (h j) :=
  D.link_bind _

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.Diag
