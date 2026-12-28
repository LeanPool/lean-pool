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

public import LeanPool.ShortBinaryCodes.Pin32LiftLinear
import Mathlib.Data.Fintype.Card

/-! The automorphism count on labelled positions.  A transposition of equal
columns has to be counted even though it fixes every word of the code. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Pin32
open Finset Sharp32 Sharp32.Orbit32 Sep32
noncomputable section

/-- Decompose each permutation uniquely into a permutation fixing zero and
the swap of zero with the image of zero.  This is a bijection of finite sets. -/
def splitAut (C : Space 32) (h : parityAt C 0) :
    isometries C ≃ {p : P // Carries C C p ∧ p 0 = 0} × {i : Fin 32 // parityAt C i} where
  toFun p :=
    let t := align_swap h h p.val p.property
    (⟨_,t.2.1,t.1⟩,⟨p.val 0,parity_pull h p.property⟩)
  invFun z :=
    ⟨z.1.val.trans (Equiv.swap 0 z.2.val),
      fun w => (swap_mem_iff h z.2.property w).trans (z.1.property.1 _)⟩
  left_inv p := by
    apply Subtype.ext
    apply Equiv.ext
    intro j
    change Equiv.swap 0 (p.val 0) (Equiv.swap 0 (p.val 0) (p.val j)) = p.val j
    simp
  right_inv z := by
    rcases z with ⟨⟨p,_,hp⟩,⟨i,_⟩⟩
    apply Prod.ext
    · apply Subtype.ext
      apply Equiv.ext
      intro j
      change Equiv.swap 0 (Equiv.swap 0 i (p 0)) (Equiv.swap 0 i (p j)) = p j
      rw [hp,Equiv.swap_apply_left]
      simp
    · apply Subtype.ext
      change Equiv.swap 0 i (p 0) = i
      rw [hp,Equiv.swap_apply_left]

open scoped Classical in
theorem aut_count (C : Space 32) (h : parityAt C 0) :
    Nat.card (isometries C) = Nat.card {p : P // Carries C C p ∧ p 0 = 0} *
      Nat.card {i : Fin 32 // parityAt C i} := by
  rw [Nat.card_congr (splitAut C h),Nat.card_prod]

open scoped Classical in
theorem parity_count (C : Space 32) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank B C = 10) (h : parityAt C 0) :
    Nat.card {i : Fin 32 // parityAt C i} =
      if ∃ j : Fin 32, j ≠ 0 ∧ parityAt C j then 2 else 1 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have p : parityAt C = uncovered C := funext fun i => propext (uncovered_iff C hd hk i).symm
  have le : (univ.filter (parityAt C)).card ≤ 2 := by
    rw [p]
    exact uncovered_at_most_two C hd hk
  by_cases ex : ∃ j : Fin 32, j ≠ 0 ∧ parityAt C j
  · rw [ite_eq_left ex]
    obtain ⟨j,ne,a⟩ := ex
    have sub : ({j,0} : Finset (Fin 32)) ⊆ univ.filter (parityAt C) := by
      intro i hi
      rcases mem_insert.mp hi with rfl|b
      · exact mem_filter.mpr ⟨mem_univ _,a⟩
      · rw [mem_singleton.mp b]
        exact mem_filter.mpr ⟨mem_univ _,h⟩
    have lo := card_le_card sub
    rw [card_pair ne] at lo
    exact le_antisymm le lo
  · rw [ite_eq_right ex]
    apply card_eq_one.mpr
    refine ⟨0,?_⟩
    ext j
    rw [mem_singleton,mem_filter]
    constructor
    · exact fun t => Classical.byContradiction fun ne => ex ⟨j,ne,t.2⟩
    · rintro rfl
      exact ⟨mem_univ _,h⟩

theorem fixed_extended_iff (D : Space 32) (hw : Allowed D) (hk : Module.finrank B D = 10)
    (hz : ∀ x : D, x.val 0 = 0) (f : D →ₗ[B] B) (p : P) :
    (Carries (extended D f) (extended D f) p ∧ p 0 = 0) ↔
      Carries D D p ∧ transports D p f f := by
  constructor
  · exact fun e => (carries_extended D hz f f p e.2).mp e.1
  · intro e
    have t := base_fixes D hw hk hz e.1
    exact ⟨(carries_extended D hz f f p t).mpr e,t⟩

theorem aut_count_extended (D : Space 32) (hw : Allowed D) (hk : Module.finrank B D = 10)
    (hz : ∀ x : D, x.val 0 = 0) (f : D →ₗ[B] B) :
    Nat.card (isometries (extended D f)) =
      Nat.card {p : P // Carries D D p ∧ transports D p f f} *
      Nat.card {i : Fin 32 // parityAt (extended D f) i} := by
  have q : (fun p : P => Carries (extended D f) (extended D f) p ∧ p 0 = 0) =
      (fun p : P => Carries D D p ∧ transports D p f f) :=
    funext fun p => propext (fixed_extended_iff D hw hk hz f p)
  rw [aut_count _ (extended_parity D hw hz f),q]

open scoped Classical in
theorem aut_count_iso (D : Space 32) (hw : Allowed D) (hk : Module.finrank B D = 10)
    (hz : ∀ x : D, x.val 0 = 0) (f : D →ₗ[B] B) :
    Nat.card (isometries (extended D f)) =
      Nat.card {p : isometries D // transports D p.val f f} *
      Nat.card {i : Fin 32 // parityAt (extended D f) i} := by
  let e : {p : P // Carries D D p ∧ transports D p f f} ≃
      {p : isometries D // transports D p.val f f} := {
    toFun := fun p => ⟨⟨p.val,p.property.1⟩,p.property.2⟩
    invFun := fun p => ⟨p.val.val,p.val.property,p.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [aut_count_extended D hw hk hz f,Nat.card_congr e]

theorem marked_fixed_count (r : Rows) (hw : Allowed (shifted r 0))
    (hk : Module.finrank B (shifted r 0) = 10)
    (hz : ∀ x : shifted r 0, x.val 0 = 0) (c : Point) :
    Nat.card (isometries (marked r c)) =
      Nat.card {p : isometries (shifted r 0) // c = columnAction r hk p.val p.property c} *
      Nat.card {i : Fin 32 // parityAt (marked r c) i} := by
  let D := shifted r 0
  let f := form r hk c
  have q : (fun p : isometries D => transports D p.val f f) =
      (fun p : isometries D => c = columnAction r hk p.val p.property c) := by
    funext p
    apply propext
    have e := transports_linear r p.val _ (columnAction_spec r hk p.val p.property) f f
    simpa only [f,bits_form] using e
  rw [← extended_form r hk,aut_count_iso _ hw hk hz,q]

end
end LeanPool.ShortBinaryCodes.General.Pin32
