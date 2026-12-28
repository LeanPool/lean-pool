/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexCode
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Walsh products without division and the diagonal terms in a triple convolution. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

variable [Fintype (Form V)]

theorem integer_product (d e : V → ℤ) (h : Form V) :
    (∑ a : Form V, coeff d ⊤ a * coeff e ⊤ (h + a)) =
    (Fintype.card V : ℤ) * coeff (fun x => d x * e x) ⊤ h := by
  calc
    _ = ∑ a : Form V, ∑ v, coeff d ⊤ a * spin (a v) * (e v * spin (h v)) := by
      apply sum_congr rfl
      intro a _
      rw [plain e, mul_sum]
      apply sum_congr rfl
      intro v _
      rw [LinearMap.add_apply, spin_add]
      ring
    _ = _ := by
      rw [sum_comm, plain (fun x => d x * e x), mul_sum]
      apply sum_congr rfl
      intro v _
      rw [← sum_mul, integer_inversion, card_forms]
      ring

theorem integer_cube (d : V → ℤ) (h : Form V) :
    (∑ a : Form V, coeff d ⊤ a *
      ∑ b : Form V, coeff d ⊤ b * coeff d ⊤ (h + a + b)) =
    (Fintype.card V : ℤ) ^ 2 * coeff (fun x => d x ^ 3) ⊤ h := by
  simp_rw [integer_product d d, mul_left_comm (coeff d ⊤ _) (Fintype.card V : ℤ)]
  rw [← mul_sum, integer_product, ← mul_assoc, ← sq]
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]

omit [Fintype V] in
theorem triple_pairs (A : Form V → ℤ) (ha : ∀ a, 0 ≤ A a) (h : Form V) :
    3 * A h * (∑ a, A a ^ 2) - 2 * A h ^ 3 ≤
    ∑ a, A a * ∑ b, A b * A (h + a + b) := by
  classical
  have inner (a : Form V) (u : a ≠ h) :
      2 * A h * A a ≤ ∑ b, A b * A (h + a + b) := by
    calc
      _ = ∑ b ∈ ({a, h} : Finset (Form V)), A b * A (h + a + b) := by
        rw [sum_pair u, add_assoc, add_own, add_zero, add_right_comm h a h, add_own, zero_add]
        ring
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun b _ _ => mul_nonneg (ha b) (ha _))
  rw [← add_sum_erase _ (fun a => A a * ∑ b, A b * A (h + a + b)) (mem_univ h),
      ← add_sum_erase _ (fun a => A a ^ 2) (mem_univ h), add_own]
  simp only [zero_add, ← sq]
  have i : 2 * A h * (∑ a ∈ univ.erase h, A a ^ 2) ≤
      ∑ a ∈ univ.erase h, A a * ∑ b, A b * A (h + a + b) := by
    rw [mul_sum]
    exact sum_le_sum fun a ea => by
      rw [sq, ← mul_assoc, mul_comm _ (A a)]
      exact mul_le_mul_of_nonneg_left (inner a (mem_erase.mp ea).1) (ha a)
  rw [← add_sum_erase _ (fun a => A a ^ 2) (mem_univ h)]
  linarith only [i]

end
end ThreeWeight.General.IntegralWalsh
