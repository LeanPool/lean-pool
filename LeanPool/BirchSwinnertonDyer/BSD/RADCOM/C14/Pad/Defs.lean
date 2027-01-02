/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Book.Enc

/-! Controlled additive shifts on a binary box times an auxiliary. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet

/-- Action on a group letter `u` plus auxiliary. -/
structure Pad (W : Coh) [W.Metric] (G : Type) where
  /-- The book of encodings used by the pad. -/
  book : W.Book
  /-- The encoded group letter. -/
  u : book.Enc G
  /-- The auxiliary object of the pad. -/
  aux : W.C.Ob

namespace Pad
variable {W : Coh} [W.Metric] {G α : Type} (S : Pad W G)

/-- The separator object: the box of the binary encoding times the auxiliary object. -/
def sep : W.C.Ob := S.u.box * S.aux

variable [AddCommGroup G]

/-- The permutation of `α × G` adding `f a.1` to the second coordinate. -/
def shear (f : α → G) : Equiv.Perm (α × G) where
  toFun a := (a.1, a.2 + f a.1)
  invFun a := (a.1, a.2 - f a.1)
  left_inv _ := by simp
  right_inv _ := by simp

/-- Controlled move on `b.box * S.sep`. -/
def move (b : S.book.Enc α) (f : α → G) : W.C.Back.Arr :=
  (b.prod S.u).arrow (b.prod S.u) (shear f) * S.aux.back.id

/-- The generic arrow of the controlled shift by `f` on the encoding `b`. -/
def shift (b : S.book.Enc α) (f : α → G) : W.G.Back.Arr :=
  W.Harr (S.move b f)

/-- Plain move on `S.sep`. -/
def slide (r : G) : W.C.Back.Arr :=
  S.u.arrow S.u (Equiv.addRight r) * S.aux.back.id

end Pad
end OAI.NumberTheory.BSD.RADCOM.C14
