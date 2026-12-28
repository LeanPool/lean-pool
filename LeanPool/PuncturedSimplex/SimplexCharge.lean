/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexCubic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Sign errors and punctures relative to one character. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

open Classical in
/-- Nonzero points with signed value −1 after twisting by the chosen form. -/
def flaws (d : V → ℤ) (a : Form V) : Finset V :=
  univ.filter fun x => x ≠ 0 ∧ d x * spin (a x) = -1

variable {d : V → ℤ}

open Classical in
theorem trace_debit (a : Form V)
    (ran : ∀ x, x ≠ 0 → d x = 0 ∨ d x = 1 ∨ d x = -1)
    (diag : d 0 = (holes d).card + (1 : ℤ))
    (E : Finset V) (zero : 0 ∈ E) :
    (∑ x ∈ E, d x * spin (a x)) = E.card + ((holes d).card : ℤ) -
      (E.filter fun x => x ∈ holes d).card -
      2 * (E.filter fun x => x ∈ flaws d a).card := by
  have point (x : V) : d x * spin (a x) =
      (1 : ℤ) + (if x = 0 then ((holes d).card : ℤ) else 0) -
        (if x ∈ holes d then 1 else 0) - 2 * (if x ∈ flaws d a then 1 else 0) := by
    by_cases h : x = 0
    · simp [h, diag, holes, flaws, add_comm]
    rw [ite_eq_right h]
    have t : spin (a x) = 1 ∨ spin (a x) = -1 := by unfold spin; split <;> simp
    rcases ran x h with q | q | q <;> rcases t with e | e <;>
      simp [holes, flaws, q, e, h]
  simp_rw [point]
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_boole, sum_boole]
  simp [zero]

theorem walsh_debit (a : Form V)
    (ran : ∀ x, x ≠ 0 → d x = 0 ∨ d x = 1 ∨ d x = -1)
    (diag : d 0 = (holes d).card + (1 : ℤ)) :
    (Fintype.card V : ℤ) - coeff d ⊤ a = 2 * (flaws d a).card := by
  rw [plain, trace_debit a ran diag univ (mem_univ _)]
  simp

open Classical in
theorem lower_trace (pos : ∀ b, 0 ≤ coeff d ⊤ b)
    (a : Form V) (U : Plane V) :
    (Fintype.card U : ℤ) * coeff d ⊤ a ≤
    (Fintype.card V : ℤ) * ∑ u ∈ inner U, d u * spin (a u) := by
  let _ := allForms (V := V)
  have t := trace_inversion d U (a.comp U.subtype) 0
  rw [card_forms] at t
  simp only [map_zero, spin_zero, mul_one] at t
  have h : traceSum d U (a.comp U.subtype) 0 =
      ∑ u ∈ inner U, d u * spin (a u) := by
    rw [traceSum, plain, inner_sum U (fun x => d x * spin (a x))]
    simp
  rw [← h, t]
  have eq : pull U (a.comp U.subtype) a = 0 := add_own _
  calc
    _ = coeff d ⊤ a * ∑ u : U, spin (pull U (a.comp U.subtype) a u) := by
      simp [eq, mul_comm]
    _ ≤ _ := single_le_sum (f := fun b : Form V =>
        coeff d ⊤ b * ∑ u : U, spin (pull U (a.comp U.subtype) b u))
      (fun b _ => mul_nonneg (pos b) (spin_nonneg _)) (mem_univ a)

end
end ThreeWeight.General.IntegralWalsh
