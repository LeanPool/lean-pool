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

public import LeanPool.BinaryThreeWeight.SideCoordinates
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Walsh residues determine the relative centres of the three cosets. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Eight
open Finset Bias

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

/-- A sign character on an additive group. -/
def Ch (a : X → ℤ) : Prop := IsSign a ∧ ∀ x y, a (x+y) = a x * a y

theorem Ch.zero {a : X → ℤ} (p : Ch a) : a 0 = 1 := by
  have k := p.2 0 0
  rw [zero_add] at k
  rcases p.1 0 with h|h <;> rw [h] at k <;> omega

theorem NontrivialSign.ch {a : X → ℤ} (p : NontrivialSign a) : Ch a := ⟨p.1,p.2.1⟩

theorem Ch.mul {a b : X → ℤ} (p : Ch a) (q : Ch b) : Ch fun x => a x * b x := by
  refine ⟨?_,?_⟩
  · intro x
    rcases p.1 x with h|h <;> rcases q.1 x with e|e <;> simp [e,h]
  intro x y
  simp only [p.2,q.2]
  ring

variable [Fintype X] [Fintype Y]

open scoped Classical in
theorem NontrivialSign.cancel {a : X → ℤ} (p : NontrivialSign a) : ∑ x, a x = 0 := by
  obtain ⟨u,hu⟩ := p.2.2
  have t : ∑ x, a (x+u) = ∑ x, a x := Equiv.sum_comp (Equiv.addRight u) a
  simp only [p.2.1,hu,mul_neg_one,sum_neg_distrib] at t
  omega

open scoped Classical in
/-- The sum of `s` weighted by the pole sign. -/
noncomputable def full (s : X → ℤ) := ∑ x, pole x * s x
open scoped Classical in
/-- Sum of `pole x * s x` over the arguments where `a` is one. -/
noncomputable def half (s a : X → ℤ) :=
  ∑ x, (pole x * s x) * (if a x = 1 then 1 else 0)

open scoped Classical in
theorem Ch.full_eq {s : X → ℤ} (k : Ch s) : full s = 2 - ∑ x, s x := by
  have point (x : X) : pole x * s x = (if x = 0 then 2 else 0) - s x := by
    by_cases e : x = 0 <;> simp [e,pole,k.zero]
  simp only [full,point,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]

theorem half_eq {s a : X → ℤ} (_k : Ch s) (h : NontrivialSign a) :
    2 * half s a = full s + full (fun x => s x * a x) := by
  rw [half,mul_sum,full,full,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rcases h.1 x with t|t <;> rw [t] <;> norm_num
  ring

open scoped Classical in
theorem Ch.possible (n : Fintype.card X = 8) {s : X → ℤ} (k : Ch s) :
    full s = -6 ∨ full s = 2 := by
  rw [k.full_eq]
  have z := Bias.char_sum s k.1 k.2
  rw [n] at z
  omega

open scoped Classical in
theorem half_possible (n : Fintype.card X = 8) {s a : X → ℤ} (k : Ch s)
    (h : NontrivialSign a) : half s a = -2 ∨ half s a = 2 := by
  have e := half_eq k h
  have p := k.possible n
  have q := (k.mul h.ch).possible n
  have impossible : full s = -6 → full (fun x => s x * a x) = 2 := by
    intro t
    rw [k.full_eq] at t
    have all : ∀ x, s x = 1 := by
      have d := k.1.total
      rw [plus,n] at d
      have eq : univ.filter (fun x => s x = 1) = univ := by
        apply eq_of_subset_of_card_le (subset_univ _)
        rw [card_univ,n]
        omega
      intro x
      exact (mem_filter.mp (eq.symm ▸ mem_univ x : x ∈ univ.filter fun x => s x = 1)).2
    rw [(k.mul h.ch).full_eq]
    simp [all,h.cancel]
  omega

open scoped Classical in
/-- The coefficient of a table against the product of two test functions. -/
def coeff (f : X → Y → ℤ) (s : X → ℤ) (t : Y → ℤ) :=
  ∑ x, ∑ y, f x y * s x * t y

theorem first_eq (s : X → ℤ) (t : Y → ℤ) : coeff first s t = -full s * full t := by
  simp only [coeff,first,full,← sum_neg_distrib,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

open scoped Classical in
theorem mixed_eq (s : X → ℤ) (t : Y → ℤ) {a : X → ℤ} {b : Y → ℤ} (q : NontrivialSign b) :
    coeff (mixed a b) s t = -full s * full t + 2 * half s a * half t b := by
  simp only [coeff,mixed,full,half,← sum_neg_distrib,sum_mul,mul_sum,← sum_add_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  by_cases e : a x = 1 <;> rcases q.1 y with h|h <;> simp [e,h] <;> ring

open scoped Classical in
theorem residues (n : Fintype.card X = 8) (m : Fintype.card Y = 8)
    {s : X → ℤ} {t : Y → ℤ} {a : X → ℤ} {b : Y → ℤ}
    (k : Ch s) (l : Ch t) (p : NontrivialSign a) (q : NontrivialSign b) :
    coeff first s t % 16 = 12 ∧ coeff (mixed a b) s t % 16 = 4 := by
  rw [first_eq,mixed_eq _ _ q]
  rcases k.possible n with h|h <;> rcases l.possible m with j|j <;>
    rcases half_possible n k p with r|r <;> rcases half_possible m l q with u|u <;>
    rw [h,j,r,u] <;> decide

end LeanPool.BinaryThreeWeight.Unrestricted.Eight
