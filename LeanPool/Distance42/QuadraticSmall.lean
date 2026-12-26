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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.NormNum

/-!
# Small supports of binary quadratic functions on 64 points

The zero-frequency Walsh coefficient is 32 when the support is nonempty
and has at most 18 points. Every other nonzero coefficient has the same
absolute value, as seen by comparing the translated character sums.
-/

@[expose] public section
namespace FlatGap
open Finset
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

namespace QuadraticSmall

/-- Integer sign of a binary symbol. -/
private def sgn (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

private theorem change_sign : ∀ p r : ZMod 2, p ≠ 0 → sgn (p + r) = -sgn r := by decide

/-- The sum of the signs of the function values over the binary message space. -/
private def walsh (f : V → ZMod 2) : ℤ := ∑ x, sgn (f x)

private theorem orthogonal (a : V →ₗ[ZMod 2] ZMod 2) (ha : a ≠ 0) :
    ∑ x, sgn (a x) = 0 := by
  obtain ⟨u, hu⟩ := Classical.not_forall.mp (show ¬∀ x, a x = 0 from
    fun h => ha (LinearMap.ext h))
  have e := Equiv.sum_comp (Equiv.addLeft u) (fun x => sgn (a x))
  change (∑ x, sgn (a (u + x))) = ∑ x, sgn (a x) at e
  have flip (x : V) : sgn (a (u + x)) = -sgn (a x) := by
    rw [map_add]
    exact change_sign _ _ hu
  simp only [flip, sum_neg_distrib] at e
  omega

omit [AddCommGroup V] [Module (ZMod 2) V] in
private theorem total (hd : Fintype.card V = 64) (f : V → ZMod 2) :
    walsh f = 64 - 2 * ((univ.filter fun x => f x ≠ 0).card : ℤ) := by
  have row : ∀ p : ZMod 2, sgn p = 1 - (if p ≠ 0 then 2 else 0 : ℤ) := by decide
  simp only [walsh, row, sum_sub_distrib, sum_ite, sum_const_zero, add_zero,
    sum_const, nsmul_eq_mul, card_univ, hd]
  omega

private theorem sliced (f : V → ZMod 2) (a : V →ₗ[ZMod 2] ZMod 2) (ha : a ≠ 0) :
    walsh (fun x => f x + a x) =
      4 * ((univ.filter fun x => f x ≠ 0 ∧ a x ≠ 0).card : ℤ) -
      2 * ((univ.filter fun x => f x ≠ 0).card : ℤ) := by
  have row : ∀ p r : ZMod 2, sgn (p + r) =
      sgn r + (if p ≠ 0 ∧ r ≠ 0 then 4 else 0 : ℤ) -
      (if p ≠ 0 then 2 else 0 : ℤ) := by decide
  simp only [walsh, row, sum_sub_distrib, sum_add_distrib, orthogonal a ha,
    sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  omega

omit [Module (ZMod 2) V] in
/-- A nonzero Walsh sum rules out translations that reverse every sign. -/
private theorem fixed (f : V → ZMod 2) (hf : walsh f ≠ 0) (x : V)
    (h : ∀ y, f (x + y) = f x + f y) : f x = 0 := by
  by_contra ne
  have e := Equiv.sum_comp (Equiv.addLeft x) (fun y => sgn (f y))
  change (∑ y, sgn (f (x + y))) = walsh f at e
  have flip (y : V) : sgn (f (x + y)) = -sgn (f y) := by
    rw [h]
    exact change_sign _ _ ne
  simp only [flip, sum_neg_distrib] at e
  unfold walsh at *
  omega

private theorem lower (hd : Fintype.card V = 64) (q : V → ZMod 2)
    (hq : ∀ x : V, ∃ b : V →ₗ[ZMod 2] ZMod 2, ∀ y : V, q (x + y) = q x + q y + b y)
    (hn : ∃ x, q x ≠ 0) :
    16 ≤ (univ.filter fun x => q x ≠ 0).card := by
  have w := total hd q
  by_contra! small
  obtain ⟨x, hx⟩ := hn
  obtain ⟨b, hb⟩ := hq x
  by_cases z : b = 0
  · subst b
    exact hx (fixed q (by omega) x (by simpa using hb))
  have e := Equiv.sum_comp (Equiv.addLeft x) (fun y => sgn (q y))
  change (∑ y, sgn (q (x + y))) = walsh q at e
  have flip (y : V) : sgn (q (x + y)) = -sgn (q y + b y) := by
    rw [hb, add_assoc]
    exact change_sign _ _ hx
  simp only [flip, sum_neg_distrib] at e
  change -walsh (fun y => q y + b y) = walsh q at e
  rw [sliced q b z] at e
  omega

omit [Module (ZMod 2) V] in
private theorem square (f : V → ZMod 2) :
    walsh f ^ 2 = ∑ x, ∑ y, sgn (f (x + y)) * sgn (f y) := by
  have shift (y : V) : (∑ x, sgn (f (x + y))) = walsh f :=
    Equiv.sum_comp (Equiv.addRight y) (fun x => sgn (f x))
  rw [sum_comm]
  simp only [← sum_mul, shift, ← mul_sum, sq]
  rfl

private theorem correlation (f : V → ZMod 2) (x : V) (b : V →ₗ[ZMod 2] ZMod 2)
    (h : ∀ y, f (x + y) = f x + f y + b y) :
    (∑ y, sgn (f (x + y)) * sgn (f y)) = sgn (f x) * ∑ y, sgn (b y) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [h]
  exact (by decide : ∀ p r s : ZMod 2, sgn (p + r + s) * sgn r = sgn p * sgn s) _ _ _

private theorem dvd_square (hd : Fintype.card V = 64) (q : V → ZMod 2)
    (hq : ∀ x : V, ∃ b : V →ₗ[ZMod 2] ZMod 2, ∀ y : V, q (x + y) = q x + q y + b y) :
    64 ∣ walsh q ^ 2 := by
  rw [square]
  apply dvd_sum
  intro x _
  obtain ⟨b, hb⟩ := hq x
  rw [correlation q x b hb]
  by_cases z : b = 0
  · subst b
    apply dvd_mul_of_dvd_right
    simp [sgn, hd]
  rw [orthogonal b z, mul_zero]
  exact dvd_zero _

/-- At a shift with nonzero linear part both correlations vanish.
At any other shift, both functions must be invariant under translation. -/
private theorem square_twist (q : V → ZMod 2)
    (hq : ∀ x : V, ∃ b : V →ₗ[ZMod 2] ZMod 2, ∀ y : V, q (x + y) = q x + q y + b y)
    (a : V →ₗ[ZMod 2] ZMod 2) (h0 : walsh q ≠ 0)
    (ha : walsh (fun x => q x + a x) ≠ 0) :
    walsh (fun x => q x + a x) ^ 2 = walsh q ^ 2 := by
  let f := fun x => q x + a x
  rw [square, square]
  apply sum_congr rfl
  intro x _
  obtain ⟨b, hb⟩ := hq x
  have hf (y : V) : f (x + y) = f x + f y + b y := by
    simp only [f, hb, map_add]
    ac_rfl
  rw [correlation f x b hf, correlation q x b hb]
  by_cases z : b = 0
  · subst b
    rw [fixed f ha x (by simpa using hf), fixed q h0 x (by simpa using hb)]
  rw [orthogonal b z, mul_zero, mul_zero]

end QuadraticSmall

open QuadraticSmall in
theorem quadratic_small {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (hd : Fintype.card V = 64) (q : V → ZMod 2)
    (hq : ∀ x : V, ∃ b : V →ₗ[ZMod 2] ZMod 2, ∀ y : V, q (x + y) = q x + q y + b y)
    (hn : ∃ x, q x ≠ 0) (hs : (Finset.univ.filter fun x => q x ≠ 0).card ≤ 18) :
    (Finset.univ.filter fun x => q x ≠ 0).card = 16 ∧
      ∀ a : V →ₗ[ZMod 2] ZMod 2, 4 ∣ (Finset.univ.filter fun x => q x ≠ 0 ∧ a x ≠ 0).card := by
  have lo := lower hd q hq hn
  have w := total hd q
  have d := dvd_square hd q hq
  have size : (univ.filter fun x => q x ≠ 0).card = 16 := by
    by_contra bad
    rcases (show walsh q = 30 ∨ walsh q = 28 by omega) with h | h <;> norm_num [h] at d
  refine ⟨size, ?_⟩
  have pos : walsh q = 32 := by omega
  intro a
  by_cases z : a = 0
  · simp [z]
  have t := sliced q a z
  by_cases h : walsh (fun x => q x + a x) = 0
  · omega
  have alt := sq_eq_sq_iff_eq_or_eq_neg.mp (square_twist q hq a (by omega) h)
  omega

end FlatGap
