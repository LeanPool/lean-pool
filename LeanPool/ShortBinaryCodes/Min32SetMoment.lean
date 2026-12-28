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

public import LeanPool.ShortBinaryCodes.Min31Subgroup
import all LeanPool.ShortBinaryCodes.Min31Collision
import all LeanPool.ShortBinaryCodes.Min31Subgroup
import all LeanPool.ShortBinaryCodes.Min31Moments
import all LeanPool.ShortBinaryCodes.Universal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An upper bound on all column multiplicities from the span of light words. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.LowDual
open Finset
noncomputable section

variable {n : ℕ} (C D : Space n)

open scoped Classical in
/-- A first-moment bound using any subspace containing the light words. -/
theorem low_multiplicity (h : D ≤ C) (contains : ∀ x ∈ C, 2 * wt x < n → x ∈ D)
    (b : ℤ) (hb : 0 ≤ b) (wide : ∀ x : D, x ≠ 0 → (n:ℤ) - 2 * wt x.val ≤ b)
    (f : Form C) :
    (2:ℤ)^Module.finrank (ZMod 2) C * (mult C f + mult C 0) ≤
      2 * ((2:ℤ)^Module.finrank (ZMod 2) D * b + n - b) := by
  let : Fintype C := Fintype.ofFinite _
  let : Fintype D := Fintype.ofFinite _
  let i := Submodule.inclusion h
  let g (x : C) := F C x * sign (f x) + F C x
  let T := univ.image i
  have bound : (∑ x, g x) ≤ (∑ x ∈ T, g x) := by
    apply sum_le_sum_of_subset_of_nonpos (subset_univ T)
    intro x _ ne
    have miss : x.val ∉ D := by
      intro hx
      exact ne (mem_image.mpr ⟨⟨x.val,hx⟩,mem_univ _,rfl⟩)
    have hi : F C x ≤ 0 := by
      have : ¬2 * wt x.val < n := fun k => miss (contains x.val x.property k)
      rw [F_eq]
      omega
    unfold g sign
    split <;> linarith only [hi]
  unfold T at bound
  rw [sum_image (Submodule.inclusion_injective h).injOn] at bound
  have point (x : D) (_ : x ∈ univ) :
      g (i x) ≤ 2 * (b + if x = 0 then (n:ℤ) - b else 0) := by
    have e : F C (i x) = F D x := rfl
    unfold g
    rw [e, F_eq]
    unfold sign
    by_cases hx : x = 0
    · subst x; simp [wt,i]
      linarith
    simp only [ite_eq_right hx]
    split <;> linarith only [wide x hx,hb]
  have s := bound.trans (sum_le_sum point)
  unfold g at s
  rw [sum_add_distrib,first_row,(moments_zero C).1,← mul_sum,
    sum_add_distrib, sum_const,nsmul_eq_mul,card_univ,
    Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card,
    Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card,
    sum_ite_eq',ite_eq_left (mem_univ _)] at s
  simpa only [← add_sub_assoc,mul_add,Nat.cast_pow,Nat.cast_ofNat] using s

open scoped Classical in
/-- If no two coordinate forms agree and the size equals the length,
then every nonzero word has weight half the length. -/
theorem distinct_all_half (card : (2 : ℕ) ^ Module.finrank (ZMod 2) C = n)
    (unit : ∀ f : Form C, mult C f ≤ 1) (x : C) (hx : x ≠ 0) :
    2 * wt x.val = n := by
  let : Fintype C := Fintype.ofFinite _
  let : Finite (Form C) := Finite.of_injective (fun f : Form C => (f : C → ZMod 2))
    (fun _ _ e => LinearMap.ext (congrFun e))
  let : Fintype (Form C) := Fintype.ofFinite _
  have pairs : orderedCount C 0 ≤ n := by
    rw [← sum_columns_square, sum_columns]
    simpa using sum_le_sum (s := univ) (fun i _ => unit (coord C i))
  have total : (∑ y : C, (F C y)^2) ≤ (n:ℤ)^2 := by
    have cast : (2:ℤ)^Module.finrank (ZMod 2) C = n := by exact_mod_cast card
    rw [(moments_zero C).2,cast,sq]
    exact mul_le_mul_of_nonneg_left pairs (by omega)
  by_contra ne
  have strict : (∑ y : C, if y = 0 then (n:ℤ)^2 else 0) < ∑ y : C, (F C y)^2 := by
    apply sum_lt_sum
    · intro y _
      by_cases h : y = 0
      · subst y; simp [F_eq,wt]
      rw [ite_eq_right h]
      exact sq_nonneg _
    · refine ⟨x,mem_univ _,?_⟩
      rw [ite_eq_right hx,F_eq]
      exact sq_pos_of_ne_zero (by omega)
  rw [sum_ite_eq',ite_eq_left (mem_univ _)] at strict
  exact strict.not_ge total

end
end LeanPool.ShortBinaryCodes.General.LowDual
