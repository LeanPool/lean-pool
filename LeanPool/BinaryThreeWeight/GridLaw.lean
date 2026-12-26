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

public import LeanPool.BinaryThreeWeight.PrefixRows
import all LeanPool.BinaryThreeWeight.Moments
import all LeanPool.BinaryThreeWeight.Layers
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! A four by four projection is determined by its edges and two signed integers. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint.Grid
open Finset

/-- The four possible values of a two-bit block. -/
abbrev J := Fin 4
/-- An integer table indexed by a pair of two-bit blocks. -/
abbrev Table := J → J → ℤ

open scoped Classical in
/-- Sign of the binary dot product of the two block values. -/
def χ (a x : J) : ℤ :=
  if a.val &&& x.val = 1 ∨ a.val &&& x.val = 2 then -1 else 1

open scoped Classical in
/-- Indicator that the sign of the binary dot product is negative. -/
def hitBit (a x : J) : ℤ := if χ a x = -1 then 1 else 0

open scoped Classical in
/-- The coefficient of the table against the two block characters. -/
def transform (M : Table) (a b : J) : ℤ := ∑ x, ∑ y, M x y * χ a x * χ b y
open scoped Classical in
/-- The indicator of zero minus the indicator of `i`. -/
def delta (i x : J) : ℤ := (if x = 0 then 1 else 0) - (if x = i then 1 else 0)

open scoped Classical in
private theorem orth (i x : J) :
    ∑ a, hitBit a i * χ a x = 2 * delta i x := by
  revert i x
  decide +kernel

open scoped Classical in
theorem rectangle (M : Table) (i j : J) :
    (∑ a, ∑ b, hitBit a i * hitBit b j * transform M a b) =
      4 * (M i j - M i 0 - M 0 j + M 0 0) := by
  have aux (x y : J) :
      (∑ a, ∑ b, hitBit a i * hitBit b j * (M x y * χ a x * χ b y)) =
      4 * (M x y * delta i x * delta j y) := by
    have rearrange (a b : J) :
        hitBit a i * hitBit b j * (M x y * χ a x * χ b y) =
          M x y * (hitBit a i * χ a x) * (hitBit b j * χ b y) := by ring
    simp_rw [rearrange,← mul_sum,orth]
    rw [← sum_mul,← mul_sum,orth]
    ring
  have collapse (v : J → ℤ) (r : J) : ∑ x, v x * delta r x = v 0 - v r := by
    simp [delta,mul_sub,sum_sub_distrib]
  unfold transform
  simp_rw [mul_sum]
  rw [show (∑ a, ∑ b, ∑ x, ∑ y, hitBit a i * hitBit b j * (M x y * χ a x * χ b y)) =
      (∑ x, ∑ y, ∑ a, ∑ b, hitBit a i * hitBit b j * (M x y * χ a x * χ b y)) from by
      simp_rw [show ∀ a, (∑ b, ∑ x, ∑ y, hitBit a i * hitBit b j * (M x y * χ a x * χ b y)) =
        (∑ x, ∑ b, ∑ y, hitBit a i * hitBit b j * (M x y * χ a x * χ b y)) from
          fun _ => sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      simp_rw [show ∀ a, (∑ b, ∑ y, hitBit a i * hitBit b j * (M x y * χ a x * χ b y)) =
        (∑ y, ∑ b, hitBit a i * hitBit b j * (M x y * χ a x * χ b y)) from
          fun _ => sum_comm]
      rw [sum_comm]]
  simp_rw [aux,← mul_sum]
  have inner (x : J) : (∑ y, M x y * delta i x * delta j y) =
      M x 0 * delta i x - M x j * delta i x := collapse (fun y => M x y * delta i x) j
  simp_rw [inner,sum_sub_distrib]
  rw [collapse (fun x => M x 0), collapse (fun x => M x j)]
  ring

open scoped Classical in
/-- A nonnegative table of total eight with prescribed mixed transform coefficients. -/
structure Mixed (M : Table) (p q : ℤ) : Prop where
  nn : ∀ i j, 0 ≤ M i j
  total : ∑ x, ∑ y, M x y = 8
  spec : ∀ a b, a ≠ 0 → b ≠ 0 → transform M a b =
    (if a = 1 ∧ b = 1 then 4*p else 0) + (if a = 2 ∧ b = 2 then 4*q else 0)

variable {M : Table} {p q : ℤ}

open scoped Classical in
theorem Mixed.rule (h : Mixed M p q) (i j : J) :
    M i j = M i 0 + M 0 j - M 0 0 +
       p * hitBit 1 i * hitBit 1 j + q * hitBit 2 i * hitBit 2 j := by
  have z (r : J) : hitBit 0 r = 0 := by revert r; decide
  have d (a b : J) : hitBit a i * hitBit b j * transform M a b =
      (if a = 1 then if b = 1 then 4*p * hitBit 1 i * hitBit 1 j else 0 else 0) +
      (if a = 2 then if b = 2 then 4*q * hitBit 2 i * hitBit 2 j else 0 else 0) := by
    by_cases ha : a = 0
    · subst a; simp [z]
    by_cases hb : b = 0
    · subst b; simp [z]
    rw [h.spec a b ha hb]
    split_ifs <;> simp_all only [and_self, and_false, false_and] <;> try contradiction
    all_goals grind
  have t := rectangle M i j
  simp_rw [d,sum_add_distrib] at t
  simp at t
  linarith

open scoped Classical in
private theorem positive (h : Mixed M p q) (r s : ℤ) (hr : r = 1 ∨ r = -1)
    (hs : s = 1 ∨ s = -1) : 0 ≤ 8 + r * (4*p) + s * (4*q) := by
  have aux (x y : J) : 0 ≤ M x y + r * (M x y * χ 1 x * χ 1 y) +
      s * (M x y * χ 2 x * χ 2 y) + r*s*(M x y * χ 3 x * χ 3 y) := by
    have a : 0 ≤ 1 + r*(χ 1 x * χ 1 y) + s*(χ 2 x * χ 2 y) + r*s*(χ 3 x * χ 3 y) := by
      rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;> revert x y <;> decide +kernel
    convert mul_nonneg (h.nn x y) a using 1
    ring
  have w := sum_nonneg (s := univ) fun x _ => sum_nonneg (s := univ) fun y _ => aux x y
  simp only [sum_add_distrib,← mul_sum,h.total] at w
  change 0 ≤ 8 + r * transform M 1 1 + s * transform M 2 2 +
    r*s*transform M 3 3 at w
  rw [h.spec 1 1 (by decide) (by decide),h.spec 2 2 (by decide) (by decide),
    h.spec 3 3 (by decide) (by decide)] at w
  norm_num at w
  linarith

theorem Mixed.bound (h : Mixed M p q) : |p| + |q| ≤ 2 := by
  have a := positive h 1 1 (.inl rfl) (.inl rfl)
  have b := positive h 1 (-1) (.inl rfl) (.inr rfl)
  have c := positive h (-1) 1 (.inr rfl) (.inl rfl)
  have d := positive h (-1) (-1) (.inr rfl) (.inr rfl)
  rw [abs_eq_max_neg,abs_eq_max_neg]
  omega

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Grid
