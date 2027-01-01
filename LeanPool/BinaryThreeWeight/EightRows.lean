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

public import LeanPool.BinaryThreeWeight.SliceShape
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A second slice has eighteen positive signs. Its rows have odd
parity, and ratios of rows are affine characters. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Eight
open Finset Bias

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]

/-- A sign table multiplicative in each of its two arguments. -/
structure Bi (B : X → Y → ℤ) : Prop where
  pm : ∀ x, IsSign (B x)
  addX : ∀ x u y, B (x+u) y = B x y * B u y
  addY : ∀ x y v, B x (y+v) = B x y * B x v

open scoped Classical in
/-- An eight-by-eight sign table with prescribed sums and rectangular products. -/
structure Tableau (r : X → Y → ℤ) : Prop where
  left : Fintype.card X = 8
  right : Fintype.card Y = 8
  sign : ∀ x, IsSign (r x)
  total : ∑ x, ∑ y, r x y = -28
  odd : ∀ x, let n := ∑ y, r x y
             n = -6 ∨ n = -2 ∨ n = 2 ∨ n = 6
  rectangle : ∃ B : X → Y → ℤ, Bi B ∧ ∀ x y u v,
    r (x+u) (y+v) * r (x+u) y * r x (y+v) * r x y = B u v

open scoped Classical in
/-- The sign equal to one at zero and negative one elsewhere. -/
noncomputable def pole (y : Y) : ℤ := if y = 0 then 1 else -1

omit [Fintype X] [Fintype Y] in
open scoped Classical in
theorem Bi.at_zero {B : X → Y → ℤ} (k : Bi B) (v : Y) : B 0 v = 1 := by
  have e := k.addX 0 0 v
  rw [zero_add] at e
  rcases k.pm 0 v with h|h <;> rw [h] at e <;> omega

omit [Fintype X] [Fintype Y] in
open scoped Classical in
theorem Bi.zero_at {B : X → Y → ℤ} (k : Bi B) (u : X) : B u 0 = 1 := by
  have e := k.addY u 0 0
  rw [zero_add] at e
  rcases k.pm u 0 with h|h <;> rw [h] at e <;> omega

omit [Fintype X] [Fintype Y] in
open scoped Classical in
/-- The subgroup of arguments whose entire row is one. -/
def Bi.leftKer {B : X → Y → ℤ} (k : Bi B) : AddSubgroup X where
  carrier := {x | ∀ y, B x y = 1}
  zero_mem' := k.at_zero
  add_mem' := by
    intro x u hx hu y
    rw [k.addX,hx y,hu y,mul_one]
  neg_mem' := by
    intro x hx y
    have e := k.addX (-x) x y
    rwa [neg_add_cancel,k.at_zero,hx y,mul_one,eq_comm] at e

omit [Fintype X] in
open scoped Classical in
theorem Bi.row {B : X → Y → ℤ} (k : Bi B) (size : Fintype.card Y = 8) (u : X) :
    (∑ v, pole v * B u v) = if u ∈ k.leftKer then -6 else 2 := by
  have e (v : Y) : pole v * B u v = (if v = 0 then 2 else 0) - B u v := by
    by_cases h : v = 0
    · simp [pole,h,k.zero_at]
    simp [pole,h]
  simp only [e,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  split
  · rename_i h
    have t (v : Y) : B u v = 1 := h v
    norm_num [t,size]
  rename_i ne
  obtain ⟨y,hy⟩ := Classical.not_forall.mp (show ¬∀ y, B u y = 1 from ne)
  have t : ∑ v, B u (v+y) = ∑ v, B u v := Equiv.sum_comp (Equiv.addRight y) _
  simp only [k.addY,(k.pm u y).resolve_left hy,mul_neg_one,sum_neg_distrib] at t
  omega

omit [Fintype X] in
open scoped Classical in
theorem puncture (g : Y → ℤ) (size : Fintype.card Y = 8) (pm : IsSign g)
    (big : (∑ x, g x) = -6 ∨ (∑ x, g x) = 6) :
    ∃ b, ∀ v, g (b+v) = g b * pole v := by
  have aux (f : Y → ℤ) (s : IsSign f) (h : (∑ x, f x) = -6) :
      ∃ b, ∀ v, f (b+v) = f b * pole v := by
    have e := s.total
    rw [h,size,plus] at e
    obtain ⟨b,r⟩ := card_eq_one.mp (show (univ.filter fun y => f y = 1).card = 1 by omega)
    have l (z : Y) : f z = 1 ↔ z = b := by
      simpa using (show z ∈ univ.filter (fun y => f y = 1) ↔ z ∈ ({b} : Finset Y)
        from r ▸ Iff.rfl)
    refine ⟨b,fun v => ?_⟩
    rw [(l b).mpr rfl,one_mul,pole]
    split
    · rename_i hv
      rw [hv,add_zero,(l b).mpr rfl]
    exact (s _).resolve_left (fun d => by
      have : v = 0 := add_left_cancel (((l _).mp d).trans (add_zero b).symm)
      contradiction)
  rcases big with h|h
  · exact aux g pm h
  obtain ⟨b,r⟩ := aux (fun y => -g y) (fun y => by
    rcases pm y with e|e <;> simp [e]) (by rw [sum_neg_distrib,h])
  exact ⟨b,fun v => by simpa using r v⟩

end LeanPool.BinaryThreeWeight.Unrestricted.Eight
