/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.IntegralWalshDefs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Integer character sums for punctured binary simplex codes. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

/-- The additive character sending zero to 1 and one to −1. -/
def spin (t : ZMod 2) : ℤ := if t = 0 then 1 else -1

theorem spin_add (u v : ZMod 2) : spin (u + v) = spin u * spin v := by
  exact (by decide : ∀ a b, spin (a + b) = spin a * spin b) u v

@[simp] theorem spin_zero : spin 0 = 1 := rfl

@[simp] theorem spin_double (t : ZMod 2) : spin t * spin t = 1 :=
  (by decide : ∀ t, spin t * spin t = 1) t

theorem spin_inj : Function.Injective spin := by
  exact fun x y => (by decide : ∀ x y, spin x = spin y → x = y) x y

theorem plain (d : V → ℤ) (a : Form V) :
    coeff d ⊤ a = ∑ v, d v * spin (a v) := by
  apply sum_congr rfl
  intro v _
  by_cases h : a v = 0 <;> simp [spin, twist, h]

theorem spin_sum (a : Form V) (ha : a ≠ 0) : ∑ v, spin (a v) = 0 := by
  obtain ⟨w, hw⟩ : ∃ w, a w ≠ 0 := by
    by_contra! he
    exact ha (LinearMap.ext he)
  have e := Equiv.sum_comp (Equiv.addRight w) (fun x => spin (a x))
  have n : spin (a w) = -1 := ite_eq_right hw
  simp only [Equiv.coe_addRight, map_add, spin_add, n, mul_neg, mul_one, sum_neg_distrib] at e
  linarith only [e]

theorem spin_nonneg (a : Form V) : 0 ≤ ∑ v, spin (a v) := by
  by_cases h : a = 0
  · simp [h]
  · rw [spin_sum a h]

open Classical in
/-- Enumerate the dual by embedding linear forms into the finite function space. -/
@[instance_reducible] def allForms : Fintype (Form V) :=
  Fintype.ofInjective (fun a : Form V => (a : V → ZMod 2))
    (fun _ _ h => LinearMap.ext (fun v => congrFun h v))

variable [Fintype (Form V)]

omit [Fintype V] in
theorem sum_spin_over_forms (v : V) (h : v ≠ 0) : ∑ a : Form V, spin (a v) = 0 := by
  obtain ⟨b, nb, _⟩ := Submodule.exists_le_ker_of_notMem
    (show v ∉ (⊥ : Submodule (ZMod 2) V) by simpa using h)
  have e := Equiv.sum_comp (Equiv.addRight b) (fun a : Form V => spin (a v))
  have n : spin (b v) = -1 := ite_eq_right nb
  simp only [Equiv.coe_addRight, LinearMap.add_apply, spin_add, n, mul_neg, mul_one,
    sum_neg_distrib] at e
  linarith only [e]

open Classical in
omit [Fintype V] in
theorem spin_orthogonal (x y : V) :
    (∑ a : Form V, spin (a x) * spin (a y)) =
      if x = y then (Fintype.card (Form V) : ℤ) else 0 := by
  by_cases h : x = y
  · simp [h]
  have n : x + y ≠ 0 := by
    intro e
    apply h
    calc
      x = x + 0 := (add_zero x).symm
      _ = x + (y + y) := by rw [show y + y = 0 by
        simpa [two_smul] using congrArg (fun t : ZMod 2 => t • y) (by decide : (2 : ZMod 2) = 0)]
      _ = y := by rw [← add_assoc, e, zero_add]
  simp only [← spin_add, ← map_add, sum_spin_over_forms (x + y) n, ite_eq_right h]

theorem integer_inversion (d : V → ℤ) (w : V) :
    (∑ a : Form V, coeff d ⊤ a * spin (a w)) =
      (Fintype.card (Form V) : ℤ) * d w := by
  classical
  simp_rw [plain, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, spin_orthogonal]
  simp [mul_ite, mul_comm]

end
end ThreeWeight.General.IntegralWalsh
