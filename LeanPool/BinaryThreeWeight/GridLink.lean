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

public import LeanPool.BinaryThreeWeight.GridLaw
import all LeanPool.BinaryThreeWeight.Moments
import all LeanPool.BinaryThreeWeight.Layers
import Mathlib.Tactic.FinCases

/-! Construct each four-by-four table from the actual four-layer prefix. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint.Grid
open Finset

/-- The field of two elements used for binary coordinates. -/
abbrev Bit := ZMod 2
/-- One of the three two-bit blocks. -/
abbrev Block := Fin 3

/-- Index of the first low bit of block `i`. -/
def aIdx (i : Block) : Fin 6 := ⟨2*i.val,by omega⟩
/-- Index of the second low bit of block `i`. -/
def bIdx (i : Block) : Fin 6 := ⟨2*i.val+1,by omega⟩
open scoped Classical in
/-- The smaller of the two block indices other than `i`. -/
def left (i : Block) : Block := if i = 0 then 1 else 0
open scoped Classical in
/-- The larger of the two block indices other than `i`. -/
def right (i : Block) : Block := if i = 2 then 1 else 2
open scoped Classical in
/-- The low vector with a single one in coordinate `i`. -/
def unit (i : Fin 6) : K := fun j => if j = i then 1 else 0
open scoped Classical in
/-- Encode two bits as a number from zero to three with `x` as the low bit. -/
def enc (x y : Bit) : J := if x = 0 then (if y = 0 then 0 else 2)
  else (if y = 0 then 1 else 3)
/-- The two-bit value of the point in block `i`. -/
def atBlock (i : Block) (v : Point) := enc (v (unit (aIdx i))) (v (unit (bIdx i)))
open scoped Classical in
/-- The low bit of a block value. -/
def xBit (a : J) : Bit := if a.val &&& 1 = 0 then 0 else 1
open scoped Classical in
/-- The high bit of a block value. -/
def yBit (a : J) : Bit := if a.val &&& 2 = 0 then 0 else 1
/-- The low vector with block value `a` at `i` and zeros elsewhere. -/
def term (i : Block) (a : J) := xBit a • unit (aIdx i) + yBit a • unit (bIdx i)
/-- The low vector with zeros in block `i` and the remaining blocks set to `a` and `b`. -/
def freq (i : Block) (a b : J) := term (left i) a + term (right i) b
/-- The tag projecting onto high coordinate `i`. -/
def label (i : Block) : Tag := LinearMap.proj i

theorem character (i : Block) (a : J) (v : Point) :
    bitSign (v (term i a)) = χ a (atBlock i v) := by
  rw [term,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact (by decide +kernel : ∀ (b : J) (x y : Bit),
    bitSign (xBit b*x + yBit b*y) = χ b (enc x y)) _ _ _

/-- The two mixed index pairs `(1, 1)` and `(2, 2)`. -/
def special (a b : J) : Prop := (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 2)
instance (a b : J) : Decidable (special a b) := by unfold special; infer_instance

open scoped Classical in
private theorem nz (i : Block) (a b : J) (ha : a ≠ 0) : freq i a b ≠ 0 := by
  have v : freq i a b (aIdx (left i)) ≠ 0 ∨ freq i a b (bIdx (left i)) ≠ 0 := by
    revert i a b
    decide +kernel
  intro h
  rw [h] at v
  exact v.elim (· rfl) (· rfl)

open scoped Classical in
theorem model_eq (i : Block) (a b : J) (ha : a ≠ 0) (hb : b ≠ 0) (t : B) :
    model (low (freq i a b) + high t) =
      (if special a b then -1 else 1) * bitSign (label i t) := by
  obtain ⟨k,rfl⟩ := octet.surjective t
  revert i a b k
  decide +kernel

open scoped Classical in
/-- Counts of points by the values of the two blocks other than `i`. -/
def table (i : Block) (S : Finset Point) : Table :=
  fun x y => ∑ v ∈ S, if x = atBlock (left i) v then
    (if y = atBlock (right i) v then 1 else 0) else 0

open scoped Classical in
theorem transformed (i : Block) (S : Finset Point) (a b : J) :
    transform (table i S) a b = ∑ v ∈ S, bitSign (v (freq i a b)) := by
  have single (x y : J) : (∑ j, ∑ k, (if j = x then
      (if k = y then (1 : ℤ) else 0) else 0) * χ a j * χ b k) = χ a x * χ b y := by
    simp
  unfold transform table
  simp_rw [sum_mul]
  simp_rw [show ∀ x, (∑ y, ∑ v ∈ S, (if x = atBlock (left i) v then
    (if y = atBlock (right i) v then (1 : ℤ) else 0) else 0) * χ a x * χ b y) =
    ∑ v ∈ S, ∑ y, (if x = atBlock (left i) v then
    (if y = atBlock (right i) v then (1 : ℤ) else 0) else 0) * χ a x * χ b y from
      fun _ => sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [single,freq,map_add,← character,← character]
  exact (sign_add _ _).symm

/-- Sum of the tables for the zero tag and the tag of block `i`. -/
def joint (P : Prefix) (i : Block) : Table := table i (P 0) + table i (P (label i))

theorem transformed_joint (P : Prefix) (i : Block) (a b : J) :
    transform (joint P i) a b = coeff P (freq i a b) 0 + coeff P (freq i a b) (label i) := by
  rw [joint,coeff,coeff,← transformed,← transformed]
  simp only [transform,Pi.add_apply,add_mul,sum_add_distrib]

variable {s : ℤ} {P : Prefix}

private theorem lab (i : Block) : small (label i) := by
  fin_cases i
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr rfl))

open scoped Classical in
theorem mixed_value (c : Candidate s P) (i : Block) (a b : J) (ha : a ≠ 0) (hb : b ≠ 0) :
    transform (joint P i) a b = if special a b then 2 * coeff P (freq i a b) 0 else 0 := by
  obtain ⟨r,h,m⟩ := c.pass (freq i a b)
  rw [admissible,ite_eq_right (nz _ _ _ ha)] at h
  obtain ⟨f,w,e⟩ := h
  rw [transformed_joint,← m _ (.inl rfl),← m _ (lab i),e,e,← sum_add_distrib]
  by_cases d : special a b
  · rw [ite_eq_left d,mul_sum]
    apply sum_congr rfl
    intro t _
    have u := w t
    rw [model_eq i a b ha hb,ite_eq_left d] at u
    simp only [LinearMap.zero_apply,bitSign] at u ⊢
    split_ifs at u ⊢ <;> omega
  · rw [ite_eq_right d]
    apply sum_eq_zero
    intro t _
    have u := w t
    rw [model_eq i a b ha hb,ite_eq_right d] at u
    simp only [LinearMap.zero_apply,bitSign] at u ⊢
    split_ifs at u ⊢ <;> omega

private theorem even_zero (c : Candidate s P) (hs : s = 1 ∨ s = -1) (z : K) :
    2 ∣ coeff P z 0 := by
  have d := dvd_sum (s := P 0) (fun v _ =>
    show 2 ∣ bitSign (v z) - 1 by unfold bitSign; split <;> decide)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one, c.number 0 (.inl rfl)] at d
  change 2 ∣ coeff P z 0 - (6 - 1 - 1 - 1 + s*1) at d
  rcases hs with rfl|rfl <;> omega

/-- Half the coefficient of the zero layer at the repeated block frequency. -/
def param (P : Prefix) (i : Block) (a : J) := coeff P (freq i a a) 0 / 2

open scoped Classical in
theorem mixed (c : Candidate s P) (hs : s = 1 ∨ s = -1) (i : Block) :
    Mixed (joint P i) (param P i 1) (param P i 2) := by
  constructor
  · have nn (x y : J) (S : Finset Point) : 0 ≤ table i S x y := by
      apply sum_nonneg
      intro v _
      split_ifs <;> decide
    exact fun x y => add_nonneg (nn x y _) (nn x y _)
  · have tot (S : Finset Point) : ∑ x, ∑ y, table i S x y = (S.card : ℤ) := by
      have h := transformed i S 0 0
      have z : freq i 0 0 = 0 := by unfold freq term; simp [show xBit 0 = 0 by rfl,
        show yBit 0 = 0 by rfl]
      have t (x : J) : χ 0 x = 1 := by revert x; decide
      simpa only [transform,t,mul_one,z,map_zero,show bitSign 0 = 1 by rfl,
        sum_const,nsmul_eq_mul] using h
    simp only [joint,Pi.add_apply,sum_add_distrib,tot,c.number _ (.inl rfl),c.number _ (lab i)]
    clear tot
    rcases hs with rfl|rfl <;> revert i <;> decide +kernel
  · intro a b ha hb
    rw [mixed_value c i a b ha hb]
    by_cases h : special a b
    · rw [ite_eq_left h]
      unfold param
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simp only [and_self,ite_true,show (1 : J) ≠ 2 by decide,ite_false,add_zero]
        have := even_zero c hs (freq i 1 1)
        omega
      · simp only [and_self,ite_true,show (2 : J) ≠ 1 by decide,ite_false,zero_add]
        have := even_zero c hs (freq i 2 2)
        omega
    · rw [ite_eq_right h,ite_eq_right (fun e => h (.inl e)),ite_eq_right (fun e => h (.inr e)),
        add_zero]

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Grid
