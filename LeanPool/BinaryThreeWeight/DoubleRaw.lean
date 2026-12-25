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

public import LeanPool.BinaryThreeWeight.DoubleJoin
import all LeanPool.BinaryThreeWeight.Unrestricted
import all LeanPool.BinaryThreeWeight.Moments
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Retain equal pairs in the squared transform. Translate the entire
list by one column to force two zero columns if any pair coincides. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Repeat
open Finset Bias

open scoped Classical in
theorem Square.spectrum_eq {g : V → ℤ} {A : Generator} (h : Square g A) (l : Frequency) :
    transform g l = 72 - 32*(pairs A l + if l = 0 then 8 else 0) := by
  have chars : ∑ x : V, bitSign (l x) = if l = 0 then (512:ℤ) else 0 := by
    have t := orthogonal (G := V) l.toAddMonoidHom
    rw [card] at t
    have z : (∀ x, l.toAddMonoidHom x = 0) ↔ l = 0 :=
      ⟨fun e => LinearMap.ext e,fun e => by subst l; intro x; rfl⟩
    simp only [z] at t
    exact t
  have row (x : V) : (amplitude A x)^2 * bitSign (l x) =
      32 * bitSign (l x) - 32 * (g x * bitSign (l x)) +
        (if x = 0 then 2304 else 0) := by
    rw [h.eq, add_mul, sub_mul,mul_assoc]
    by_cases z : x = 0
    · subst x; simp [bitSign]
    simp [z]
  have t := square_transform A l
  simp_rw [row] at t
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,chars] at t
  unfold transform
  by_cases e : l = 0
  · subst l
    simp only [ite_true, sum_ite_eq', mem_univ] at t ⊢
    omega
  simp only [ite_eq_right e, sum_ite_eq', mem_univ,ite_true] at t ⊢
  omega

open scoped Classical in
theorem Square.bound {g : V → ℤ} {A : Generator} (h : Square g A) (l : Frequency) :
    ∃ n : ℤ, 0 ≤ n ∧ transform g l = 72 - 32*n := by
  refine ⟨pairs A l + (if l = 0 then 8 else 0), add_nonneg ?_ (by split <;> decide),
      h.spectrum_eq l⟩
  unfold pairs
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  split <;> decide

variable {g : V → ℤ} {A : Generator}

open scoped Classical in
theorem Square.toData (h : Square g A) (z : TwoZeros A) : Data g := by
  refine ⟨h.zero,h.pm,h.cubic,?_,h.bound⟩
  obtain ⟨i,j,lt,hi,hj⟩ := z
  let f (r s : Position) : ℤ := if r < s ∧ hit A 0 r s then 1 else 0
  have nn (r s : Position) : 0 ≤ f r s := by unfold f; split <;> decide
  have k : f i j = 1 := ite_eq_left ⟨lt,fun x => by rw [hi,hj,zero_add]; rfl⟩
  have a := single_le_sum (s := univ) (f := f i) (fun s _ => nn i s) (mem_univ j)
  have b := single_le_sum (s := univ) (f := fun r => ∑ s, f r s)
    (fun r _ => sum_nonneg (fun s _ => nn r s)) (mem_univ i)
  have pos : 1 ≤ pairs A 0 := by
    change 1 ≤ ∑ r, ∑ s, f r s
    omega
  have e := h.spectrum_eq 0
  simp [transform,bitSign] at e
  omega

/-- The generator obtained by adding the same frequency to every column. -/
def shift (A : Generator) (l : Frequency) : Generator where
  toFun x i := A x i + l x
  map_add' x y := by
    funext i
    simp only [map_add,Pi.add_apply]
    ac_rfl
  map_smul' a x := by
    funext i
    simp [map_smul,mul_add]

theorem Square.shifted (h : Square g A) (l : Frequency) : Square g (shift A l) := by
  refine ⟨h.zero,h.pm,h.cubic,?_⟩
  intro x
  have e : amplitude (shift A l) x = amplitude A x * bitSign (l x) := by
    unfold amplitude
    rw [sum_mul]
    exact sum_congr rfl (fun i _ => sign_add (A x i) (l x))
  rw [e,mul_pow,show bitSign (l x)^2 = 1 from
    (by decide : ∀ b : ZMod 2, bitSign b ^ 2 = 1) _,mul_one,h.eq]

open scoped Classical in
theorem Square.separate (h : Square g A) (i j : Position) (ne : i ≠ j) :
    ∃ x, A x i ≠ A x j := by
  by_contra! eq
  have q := h.shifted (col A i)
  have ai (x : V) : shift A (col A i) x i = 0 :=
    (by decide : ∀ b : ZMod 2, b+b = 0) _
  have aj (x : V) : shift A (col A i) x j = 0 := by
    change A x j + A x i = 0
    rw [← eq]
    exact ai x
  have z : TwoZeros (shift A (col A i)) := by
    rcases ne.lt_or_gt with lt|lt
    · exact ⟨i,j,lt,ai,aj⟩
    exact ⟨j,i,lt,aj,ai⟩
  exact no_two_zeros (q.toData z) q z

end LeanPool.BinaryThreeWeight.Unrestricted.Repeat
