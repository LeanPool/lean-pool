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

public import LeanPool.ShortBinaryCodes.Universal
import all LeanPool.ShortBinaryCodes.Universal
import Mathlib.Tactic.Ring

/-!
Detect a column equal to the total parity by subtracting its character
before taking the second moment. No distance hypothesis is necessary.
-/

@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Fold32
open Finset
noncomputable section

variable {n : ℕ} (C : Space n)

open scoped Classical in
/-- The coordinate at this position equals the parity of the word. -/
def IsParity (i : Fin n) : Prop :=
  ∀ w ∈ C, w i = 0 ↔ wt w % 2 = 0

open scoped Classical in
/-- Number of coordinate functionals equal to total parity. -/
def parityCount : ℕ := (univ.filter (IsParity C)).card

open scoped Classical in
/-- Equality is tested on the whole code. Zero columns are allowed. -/
def pairs : ℕ :=
  ∑ i : Fin n, (univ.filter fun j : Fin n => i < j ∧ ∀ x : C, x.val i = x.val j).card

open scoped Classical in
/-- Second moment of the signed weight after rounding odd weights down
to the previous even weight and decreasing the length by one. -/
def energy : ℤ :=
  letI : Fintype C := Fintype.ofFinite C
  ∑ x : C, ((n : ℤ) - 2 * (wt x.val : ℤ) - (if wt x.val % 2 = 0 then 1 else -1)) ^ 2

open scoped Classical in
/-- The sum of the coordinates as an additive map on the code. -/
private def parity : C →+ ZMod 2 where
  toFun x := ∑ i, x.val i
  map_zero' := by simp
  map_add' x y := by simp [sum_add_distrib]

open scoped Classical in
private theorem parity_zero (x : C) : parity C x = 0 ↔ wt x.val % 2 = 0 := by
  have eq : parity C x = (wt x.val : ZMod 2) := by
    change ∑ i, x.val i = _
    rw [wt, card_filter, Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact (by decide : ∀ b : ZMod 2, b = if b ≠ 0 then 1 else 0) (x.val i)
  rw [eq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

private theorem parity_eq (i : Fin n) :
    (∀ x : C, x.val i = parity C x) ↔ IsParity C i := by
  have test : ∀ a b : ZMod 2, a = b ↔ (a = 0 ↔ b = 0) := by decide
  constructor
  · intro h w hw
    exact (test _ _ |>.mp (h ⟨w,hw⟩)).trans (parity_zero C ⟨w,hw⟩)
  · intro h x
    exact (test _ _).mpr ((h _ x.property).trans (parity_zero C x).symm)

open scoped Classical in
private theorem corr [Fintype C] (f g : C →+ ZMod 2) :
    ∑ x, sign (f x) * sign (g x) =
      if ∀ x, f x = g x then (Fintype.card C : ℤ) else 0 := by
  have bit : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
  simpa only [AddMonoidHom.add_apply, sign_add, bit] using orthogonal (f + g)

open scoped Classical in
private theorem ordered :
    (∑ i : Fin n, ∑ j : Fin n, if ∀ x : C, x.val i = x.val j then (1 : ℤ) else 0) =
      (n : ℤ) + 2 * pairs C := by
  let e (i j : Fin n) := ∀ x : C, x.val i = x.val j
  let a (i j : Fin n) : ℤ := if i < j ∧ e i j then 1 else 0
  have row (i j : Fin n) : (if e i j then (1 : ℤ) else 0) =
      (if i = j then 1 else 0) + a i j + a j i := by
    have symm : e j i ↔ e i j := ⟨fun h x => (h x).symm,fun h x => (h x).symm⟩
    rcases lt_trichotomy i j with h | rfl | h
    · simp [a, h, h.ne, not_lt.mpr h.le]
    · simp [a,e]
    · simp [a, h, h.ne', not_lt.mpr h.le, symm]
  have forward : ∑ i, ∑ j, a i j = (pairs C : ℤ) := by simp [pairs,a,e]
  have reverse : ∑ i, ∑ j, a j i = (pairs C : ℤ) := by rw [sum_comm,forward]
  change (∑ i, ∑ j, if e i j then (1 : ℤ) else 0) = _
  simp only [row,sum_add_distrib,forward,reverse]
  simp [two_mul,add_assoc]

open scoped Classical in
private theorem square [Fintype C] :
    ∑ x : C, F C x ^ 2 = ((n : ℤ) + 2 * pairs C) * Fintype.card C := by
  have t (i j : Fin n) : ∑ x : C, sign (x.val i) * sign (x.val j) =
      (if ∀ x : C, x.val i = x.val j then (1 : ℤ) else 0) * Fintype.card C := by
    rw [ite_mul,one_mul,zero_mul]
    exact corr C (col C i) (col C j)
  rw [← ordered C]
  simp only [F,sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [t]
  apply sum_congr rfl
  intro j _
  have swap : (∀ x : C, x.val j = x.val i) ↔ (∀ x : C, x.val i = x.val j) :=
    ⟨fun h x => (h x).symm,fun h x => (h x).symm⟩
  split_ifs with h h' h'
  · rfl
  · exact (h' (swap.mp h)).elim
  · exact (h (swap.mpr h')).elim
  · rfl

open scoped Classical in
private theorem mixed [Fintype C] :
    ∑ x : C, F C x * sign (parity C x) = (parityCount C : ℤ) * Fintype.card C := by
  have t (i : Fin n) : ∑ x : C, sign (x.val i) * sign (parity C x) =
      if IsParity C i then (Fintype.card C : ℤ) else 0 := by
    simpa only [col, AddMonoidHom.coe_mk, ZeroHom.coe_mk, parity_eq] using
      corr C (col C i) (parity C)
  simp only [F,sum_mul]
  rw [sum_comm]
  simp only [t,← sum_filter,sum_const,nsmul_eq_mul,parityCount]

open scoped Classical in
/-- Exact formula in terms of equal column pairs and occurrences of parity. -/
theorem energy_eq :
    energy C = ((n : ℤ) + 1 + 2 * ((pairs C : ℤ) - parityCount C)) *
      2 ^ Module.finrank (ZMod 2) C := by
  let : Fintype C := Fintype.ofFinite C
  have row (x : C) :
      ((n : ℤ) - 2 * (wt x.val : ℤ) - (if wt x.val % 2 = 0 then 1 else -1)) ^ 2 =
        F C x ^ 2 + 1 - 2 * (F C x * sign (parity C x)) := by
    simp only [F_eq, sign, parity_zero]
    split <;> ring
  unfold energy
  simp only [row,sum_sub_distrib,sum_add_distrib,← mul_sum,square,mixed,
    sum_const,nsmul_eq_mul,card_univ,mul_one]
  rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
  push_cast
  ring

open scoped Classical in
theorem parity_of_lt
    (h : energy C < ((n : ℤ) + 1) * 2 ^ Module.finrank (ZMod 2) C) :
    ∃ i : Fin n, ∀ w ∈ C, w i = 0 ↔ wt w % 2 = 0 := by
  by_contra no
  have q : parityCount C = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro i hi
    exact no ⟨i,(mem_filter.mp hi).2⟩
  rw [energy_eq,q] at h
  have p : 0 ≤ (2 : ℤ) ^ Module.finrank (ZMod 2) C :=
    pow_nonneg (by decide) _
  exact (not_le.mpr h) (mul_le_mul_of_nonneg_right (by omega) p)

end
end LeanPool.ShortBinaryCodes.General.Fold32
