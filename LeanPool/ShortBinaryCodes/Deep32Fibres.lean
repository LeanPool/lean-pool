/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
module

public import LeanPool.ShortBinaryCodes.Mass32Defs

/-! Count genuine quotient classes of any translation-stable property. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Deep32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

/-- Cosets admitting a representative with property P. -/
abbrev cells (C : Space 32) (P : W → Prop) :=
  {s : W ⧸ C // ∃ y : W, C.mkQ y = s ∧ P y}

open scoped Classical in
theorem split_fibres (C : Space 32) (P : W → Prop)
    (stable : ∀ (y : W) (x : C), P y → P (x.val + y)) :
    Nat.card {y : W // P y} = Nat.card (cells C P) * Nat.card C := by
  choose rep eq sat using fun s : cells C P => s.property
  let glue : cells C P × C → {y : W // P y} :=
    fun p => ⟨p.2.val + rep p.1,stable _ _ (sat p.1)⟩
  have fst (s : cells C P) (x : C) : C.mkQ (glue (s,x)).val = s.val := by
    change C.mkQ (x.val + rep s) = _
    have e : C.mkQ x.val = 0 := (Submodule.Quotient.mk_eq_zero C).mpr x.property
    rw [map_add,e,zero_add,eq]
  have inj : Function.Injective glue := by
    rintro ⟨s,x⟩ ⟨t,z⟩ h
    have e : s = t := Subtype.ext
      ((fst s x).symm.trans ((congrArg (fun a => C.mkQ (Subtype.val a)) h).trans (fst t z)))
    subst t
    have k : x.val + rep s = z.val + rep s := congrArg Subtype.val h
    rw [show x = z from Subtype.ext (add_right_cancel k)]
  have sur : Function.Surjective glue := by
    rintro ⟨y,hy⟩
    let s : cells C P := ⟨C.mkQ y,y,rfl,hy⟩
    have hy' : y - rep s ∈ C := (Submodule.Quotient.eq C).mp (eq s).symm
    refine ⟨(s,⟨_,hy'⟩),Subtype.ext ?_⟩
    exact sub_add_cancel _ _
  rw [← Nat.card_prod]
  exact (Nat.card_congr (Equiv.ofBijective glue ⟨inj,sur⟩)).symm

theorem shift_layer (D : Space 32) (j : ℕ) (y : W) (x : D) (h : layer D y j) :
    layer D (x.val + y) j := by
  constructor
  · intro z
    rw [← add_assoc]
    exact h.1 (z+x)
  · obtain ⟨z,hz⟩ := h.2
    refine ⟨z+x,?_⟩
    change wt (z.val + x.val + (x.val + y)) = _
    rwa [← add_assoc,add_assoc z.val,cancelFun,add_zero]

theorem class_card (D : Space 32) (j : ℕ) :
    Nat.card {y : W // layer D y j} =
      Nat.card {s : W ⧸ D // ∃ y : W, D.mkQ y = s ∧ layer D y j} * Nat.card D :=
  split_fibres D _ (shift_layer D j)

end
end LeanPool.ShortBinaryCodes.General.Deep32
