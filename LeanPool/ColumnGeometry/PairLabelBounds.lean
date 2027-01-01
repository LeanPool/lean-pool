/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ColumnGeometry.Energy
import all LeanPool.ColumnGeometry.Energy
import all LeanPool.ColumnGeometry.Core
import all LeanPool.ColumnGeometry.TranslatedTriples

/-!
# Frequencies of column sums at one label and on a plane

Each position contributes its evaluation functional on the code. We count pairs
of positions with a given sum of functionals. The four-label sum counts pairs
whose two labels lie in the same coset of the plane, across all its cosets.
-/

@[expose] public section

namespace LeanPool.ColumnGeometry.PairEnergy
open Finset

variable (C : Code)

open scoped Classical in
/-- The frequency of a nonzero sum is bounded in terms of the number of collisions. -/
theorem oneLabel (a : Label C) (dim : Module.finrank (ZMod 2) C = 8) (hw : AllowedWeights C)
    (ha : a ≠ 0) : count C 0 - 8 ≤ count C a ∧ count C a + count C 0 ≤ 16 := by
  let : Fintype C := Fintype.ofFinite C
  let : Fintype (Label C) := Fintype.ofInjective (fun l : Label C => (l : C → ZMod 2))
    DFunLike.coe_injective
  have size : Fintype.card C = 256 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), dim, ZMod.card]
    decide
  let d (x : C) : ℤ := if weight x.val = 24 then 32 else 0
  let y (x : C) : ℤ := d x * sign (a x)
  have row (x : C) : wave C x * sign (a x) =
      8 * sign (a x) - y x + if x = 0 then 1120 else 0 := by
    have e := square C x
    rw [signed_eq] at e
    by_cases h : x = 0
    · subst x
      simp [weight] at e
      simp [y, d, sign, weight]
      omega
    rw [ite_eq_right h]
    unfold y d
    rcases hw x h with w | w | w <;> norm_num [w] at e ⊢ <;> unfold sign <;> split <;> omega
  have av := transform C a
  simp_rw [row] at av
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, char, ite_eq_right ha] at av
  simp only [mul_zero, zero_sub, sum_ite_eq', mem_univ, ↓reduceIte, size, Nat.cast_ofNat] at av
  have le : ∑ x, y x ≤ ∑ x, d x := by
    apply sum_le_sum
    intro x _
    unfold y d sign
    split_ifs <;> norm_num
  have ge : ∑ x, -d x ≤ ∑ x, y x := by
    apply sum_le_sum
    intro x _
    unfold y d sign
    split_ifs <;> norm_num
  rw [sum_neg_distrib] at ge
  have total : ∑ x, d x = (99 - 8 * count C 0) * 32 := by
    have eq := central C size hw
    simp [d, sum_ite]
    omega
  omega

open scoped Classical in
/-- At most 25 pairs have label sum in a prescribed two-dimensional subspace. -/
theorem fourLabels (a b : Label C) (dim : Module.finrank (ZMod 2) C = 8)
    (hw : AllowedWeights C) (ha : a ≠ 0) (hb : b ≠ 0) (hne : a ≠ b) :
    count C 0 + count C a + count C b + count C (a + b) ≤ 25 := by
  let : Fintype C := Fintype.ofFinite C
  let : Fintype (Label C) := Fintype.ofInjective (fun l : Label C => (l : C → ZMod 2))
    DFunLike.coe_injective
  have size : Fintype.card C = 256 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), dim, ZMod.card]
    decide
  have ab : a + b ≠ 0 := mt (label_sum_zero C a b).mp hne
  let h (x : C) := sign ((0 : Label C) x) + sign (a x) + sign (b x) + sign ((a + b) x)
  have r (x : C) : wave C x * h x ≤ 8 * h x + if x = 0 then 4480 else 0 := by
    have e := square C x
    rw [signed_eq] at e
    by_cases hx : x = 0
    · subst x
      simp [weight] at e
      simp [h, sign]
      omega
    rw [ite_eq_right hx, add_zero]
    apply mul_le_mul_of_nonneg_right
    · rcases hw x hx with t | t | t <;> norm_num [t] at e <;> omega
    · simp only [h, AddMonoidHom.add_apply, AddMonoidHom.zero_apply, sign_add]
      exact (by decide : ∀ i j : ZMod 2, 0 ≤ sign 0 + sign i + sign j + sign i * sign j) _ _
  have e := sum_le_sum (s := (univ : Finset C)) (fun x _ => r x)
  rw [sum_add_distrib, ← mul_sum] at e
  have ht : ∑ x, h x = (256 : ℤ) := by
    simp only [h, sum_add_distrib, char, ite_eq_right ha, ite_eq_right hb, ite_eq_right ab, size]
    simp
  rw [ht] at e
  simp only [h, mul_add, sum_add_distrib, transform, size] at e
  simp at e
  omega

end LeanPool.ColumnGeometry.PairEnergy
