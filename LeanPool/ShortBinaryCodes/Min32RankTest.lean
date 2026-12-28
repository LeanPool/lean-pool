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

public import LeanPool.ShortBinaryCodes.Min31Witness

/-! Kernel test for six- and seven-dimensional subcodes of a full-support complement. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Min32
open Finset Sharp32 Sharp32.Orbit32
open Odd32 (digits load idx pop xor_add addTable digits_add pop_eq)
open Odd32.Tables (in_table five)
noncomputable section

open scoped Classical in
/-- The rank of the span of the weight-twelve words in the ambient space. -/
def lowRank (D : Space 32) :=
  Module.finrank B (Submodule.span B {w | w ∈ D ∧ wt w = 12})

/-- The minimum possible rank, measured among all k-dimensional subcodes
of the specified parent. Existence is part of the statement. -/
def sharpRank (C : Space 32) (k r : ℕ) : Prop :=
  (∀ D : Space 32, D ≤ C → Module.finrank B D = k → r ≤ lowRank D) ∧
    ∃ D : Space 32, D ≤ C ∧ Module.finrank B D = k ∧ lowRank D = r

namespace Test

/-- Two coset bits and a table index. -/
abbrev Slot := Bool × Bool × Fin 32

/-- Componentwise binary addition of slot labels. -/
def merge (a b : Slot) : Slot :=
  (a.1 ^^ b.1, a.2.1 ^^ b.2.1, Odd32.join a.2.2 b.2.2)

/-- Select all slots in dimension seven and half of them in dimension six. -/
def active (seven : Bool) (a : Slot) : Bool :=
  seven || decide (a.2.2.val < 16)

/-- The designated subspace containing every weight-twelve word of the test. -/
def small (seven : Bool) (a : Slot) : Bool :=
  active seven a && (!a.1) && (seven || !a.2.1)

/-- Active slots in a test of the given dimension. -/
abbrev All (t : Bool) := {a // active t a = true}
/-- Slots in the designated low-dimensional subspace. -/
abbrev Core (t : Bool) := {a // small t a = true}

theorem core_part {t : Bool} {a : Slot} (ha : small t a = true) : active t a = true := by
  simp only [small,Bool.and_eq_true] at ha
  exact ha.1.1

theorem active_add {t : Bool} {a b : Slot} (ha : active t a = true) (hb : active t b = true) :
    active t (merge a b) = true := by
  cases t
  · have closure : ∀ i j : Fin 32, i.val < 16 → j.val < 16 → (Odd32.join i j).val < 16 := by
      decide +kernel
    simp only [active,Bool.false_or,decide_eq_true_eq,merge] at ha hb ⊢
    exact decide_eq_true (closure _ _ ha hb)
  · rfl

theorem small_add {t : Bool} {a b : Slot} (ha : small t a = true) (hb : small t b = true) :
    small t (merge a b) = true := by
  have h := active_add (core_part ha) (core_part hb)
  simp only [small,Bool.and_eq_true,Bool.not_eq_true'] at ha hb ⊢
  refine ⟨⟨h, ?_⟩, ?_⟩
  · simp [merge,ha.1.2,hb.1.2]
  cases t
  · simp only [Bool.false_or,Bool.not_eq_true'] at ha hb ⊢
    simp [merge,ha.2,hb.2]
  · rfl

open scoped Classical in
theorem all_card (seven : Bool) :
    Nat.card (All seven) = 2^(if seven then 7 else 6 : ℕ) := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  cases seven <;> decide +kernel

open scoped Classical in
theorem small_card (seven : Bool) :
    Nat.card (Core seven) = 2^(if seven then 6 else 4 : ℕ) := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  cases seven <;> decide +kernel

theorem collapse (a b : Slot) (h : merge a b = (false, false, 0)) : a = b := by
  have x := congrArg Prod.fst h
  have y := congrArg (fun s : Slot => s.2.1) h
  have z := congrArg (fun s : Slot => s.2.2) h
  have e : ∀ x y : Bool, (x ^^ y) = false → x=y := by decide
  exact Prod.ext (e _ _ x) (Prod.ext (e _ _ y)
    ((by decide +kernel : ∀ i j : Fin 32, Odd32.join i j = 0 → i=j) _ _ z))

open scoped Classical in
/-- Add the selected coset representatives to a packed table row. -/
def mask (v u w : ℕ) (a : Slot) : ℕ :=
  ((if a.1 then v else 0) ^^^ (if a.2.1 then u else 0)) ^^^ load w a.2.2

open scoped Classical in
theorem mixed (v u w : ℕ) (eq : addTable w) (a b : Slot) :
    digits (mask v u w (merge a b)) = digits (mask v u w a) + digits (mask v u w b) := by
  have lo : digits 0 = 0 := funext (by decide +kernel)
  have fold (x y : Bool) (z : ℕ) : digits (if x ^^ y then z else 0) =
      digits (if x then z else 0) + digits (if y then z else 0) := by
    cases x <;> cases y <;> simp [lo,Class32.cancelFun]
  unfold mask
  change digits (((if a.1 ^^ b.1 then v else 0) ^^^ (if a.2.1 ^^ b.2.1 then u else 0)) ^^^
    load w (Odd32.join a.2.2 b.2.2)) = _
  simp only [xor_add,digits_add eq,fold]
  rw [add_add_add_comm (digits (if a.1 then v else 0)) (digits (if b.1 then v else 0))]
  rw [add_add_add_comm (_ + _) (_ + _)]

open scoped Classical in
/-- Membership, additivity, nondegeneracy and support of the weight-twelve layer. -/
structure Checked (M : Space 32) (seven : Bool) (v u w : ℕ) : Prop where
  add : addTable w
  inside : ∀ a, digits (mask v u w a) ∈ M
  zero : ∀ a, active seven a = true → pop (mask v u w a) = 0 → a = (false,false,0)
  low : ∀ a, active seven a = true → pop (mask v u w a) = 12 → small seven a = true

end Test

end
end LeanPool.ShortBinaryCodes.General.Min32
