/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexTrace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Sharp diagonal and clique bounds for localized character sums. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

variable {d : V → ℤ} {U : Submodule (ZMod 2) V}

theorem trace_le (good : ∀ a, 0 ≤ coeff d ⊤ a) (b : Form U) (w : V) :
    traceSum d U b w ≤ traceSum d U b 0 := by
  classical
  let _ := allForms (V := V)
  have n : 0 < (Fintype.card (Form V) : ℤ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ n
  rw [trace_inversion, trace_inversion]
  apply sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (good a) (spin_nonneg _))
  rw [map_zero, spin_zero]
  exact (by decide : ∀ t, spin t ≤ 1) _

theorem trace_psd (good : ∀ a, 0 ≤ coeff d ⊤ a) (b : Form U) (S : Finset V) :
    0 ≤ ∑ x ∈ S, ∑ y ∈ S, traceSum d U b (x + y) := by
  classical
  let _ := allForms (V := V)
  have n : 0 < (Fintype.card (Form V) : ℤ) := by exact_mod_cast Fintype.card_pos
  apply nonneg_of_mul_nonneg_right _ n
  simp_rw [mul_sum, trace_inversion, map_add, spin_add]
  have step (x : V) :
      (∑ y ∈ S, ∑ a : Form V, (coeff d ⊤ a * ∑ u : U, spin (pull U b a u)) *
          (spin (a x) * spin (a y))) =
        ∑ a : Form V, ∑ y ∈ S, (coeff d ⊤ a * ∑ u : U, spin (pull U b a u)) *
          (spin (a x) * spin (a y)) := sum_comm
  simp_rw [step]
  rw [sum_comm]
  apply sum_nonneg
  intro a _
  simp_rw [← mul_sum]
  rw [← sum_mul, ← sq]
  exact mul_nonneg (mul_nonneg (good a) (spin_nonneg _)) (sq_nonneg _)

omit [Fintype V] in
theorem add_own (x : V) : x + x = 0 := by
  simpa [two_smul] using congrArg (fun t : ZMod 2 => t • x) (by decide : (2 : ZMod 2) = 0)

theorem no_negative_clique (good : ∀ a, 0 ≤ coeff d ⊤ a) (b : Form U)
    (T : Finset V) (size : traceSum d U b 0 + 1 < (T.card : ℤ)) (nz : 0 < T.card)
    (neg : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → traceSum d U b (x + y) < 0) : False := by
  classical
  apply not_lt_of_ge (trace_psd good b T)
  refine lt_of_lt_of_eq
    (sum_lt_sum_of_nonempty (card_pos.mp nz) (g := fun _ => (0 : ℤ)) ?_) (by simp)
  intro x hx
  calc
    _ ≤ ∑ y ∈ T, ((if x = y then traceSum d U b 0 + 1 else 0) - 1) := by
      apply sum_le_sum
      intro y hy
      by_cases e : x = y
      · simp [e, add_own]
      · have := neg x hx y hy e
        rw [ite_eq_right e]
        omega
    _ < 0 := by
      simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sum_ite_eq, ite_eq_left hx]
      omega

end
end ThreeWeight.General.IntegralWalsh
