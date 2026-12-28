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

public import LeanPool.BinaryThreeWeight.GridFibre
import all LeanPool.BinaryThreeWeight.Layers

/-! Necessary tests on a single layer in the small-table search. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint.Grid
open Finset

/-- The low vector with value `a` in every block. -/
def diag (a : J) := term 0 a + term 1 a + term 2 a

open scoped Classical in
theorem balance {s : ℤ} {P : Prefix} (c : Candidate s P)
    (b : Tag) (hb : small b) (a : J) (ha : a = 1 ∨ a = 2) : coeff P (diag a) b = 0 := by
  have ne : diag a ≠ 0 := by
    intro h
    have d : diag a 0 ≠ 0 ∨ diag a 1 ≠ 0 := by
      rcases ha with rfl|rfl <;> decide +kernel
    rw [h] at d
    exact d.elim (· rfl) (· rfl)
  have same (t : B) : model (low (diag a) + high t) = 1 := by
    obtain ⟨j,rfl⟩ := octet.surjective t
    rcases ha with rfl|rfl <;> revert j <;> decide +kernel
  obtain ⟨r,ok,e⟩ := c.pass (diag a)
  rw [admissible,ite_eq_right ne] at ok
  obtain ⟨f,w,m⟩ := ok
  rw [← e b hb,m]
  apply sum_eq_zero
  intro t _
  have x := w t
  rw [same,ite_eq_left rfl] at x
  rw [x,zero_mul]

open scoped Classical in
private def correction (i : Block) (j : Fin 6) (t : B) : ℤ :=
  if model (low (unit j) + high t) = 1 then 0 else bitSign (label i t) - 1

open scoped Classical in
private theorem total_even (i : Block) (j : Fin 6) :
    4 ∣ ∑ t, correction i j t := by
  rw [eight]
  revert i j
  decide +kernel

open scoped Classical in
theorem congruent {s : ℤ} {P : Prefix} (c : Candidate s P)
    (i : Block) (j : Fin 6) :
    4 ∣ coeff P (unit j) (label i) - coeff P (unit j) 0 := by
  have ne : unit j ≠ 0 := by
    intro h
    have e := congrFun h j
    simp [unit] at e
  have hb : small (label i) := by
    fin_cases i
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
  obtain ⟨r,ok,e⟩ := c.pass (unit j)
  rw [admissible,ite_eq_right ne] at ok
  obtain ⟨f,w,m⟩ := ok
  rw [← e _ hb,← e _ (.inl rfl),m,m]
  have loc (t : B) :
      4 ∣ f t * bitSign (label i t) - f t * bitSign ((0 : Tag) t) - correction i j t := by
    have x := w t
    unfold correction
    rw [show bitSign ((0 : Tag) t) = 1 by rfl,mul_one]
    by_cases h : model (low (unit j) + high t) = 1
    · rw [ite_eq_left h] at x ⊢
      simp [x]
    rw [ite_eq_right h] at x ⊢
    rcases x with x|x <;> rw [x,bitSign] <;> split <;> decide
  have y := dvd_sum (s := univ) fun t _ => loc t
  rw [sum_sub_distrib,sum_sub_distrib] at y
  exact (dvd_sub_left (total_even i j)).mp y

open scoped Classical in
/-- The number of points whose `j`-th low bit is one, as an integer. -/
def parity (S : Finset Point) (j : Fin 6) : ℤ :=
  ∑ v ∈ S, (v (unit j)).val

private theorem count (P : Prefix) (j : Fin 6) (b : Tag) :
    coeff P (unit j) b = ((P b).card : ℤ) - 2*parity (P b) j := by
  have h (x : Bit) : bitSign x = 1 - 2*(x.val : ℤ) := by revert x; decide +kernel
  simp only [coeff,h,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum,parity]

theorem xor_eq {s : ℤ} {P : Prefix} (c : Candidate s P) (hs : s = 1 ∨ s = -1)
    (i : Block) (j : Fin 6) :
    parity (P (label i)) j % 2 = parity (P 0) j % 2 := by
  have d := congruent c i j
  have hb : small (label i) := by
    fin_cases i
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
  have e : 4 ∣ size s (label i) - size s 0 := by
    rcases hs with rfl|rfl <;> fin_cases i <;> decide +kernel
  rw [count,count,c.number _ hb,c.number _ (.inl rfl)] at d
  omega

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Grid
