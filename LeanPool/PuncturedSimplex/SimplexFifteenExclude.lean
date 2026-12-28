/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexFifteenTrace
public import LeanPool.PuncturedSimplex.SimplexFifteenPeak
public import LeanPool.PuncturedSimplex.SimplexSpread
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Combining the upper bound and successive rank savings to exclude three or more flips. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh.Fifteen
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

variable {d : V → ℤ} {a : Form V} {r : ℕ}

private theorem small_side (hr : 15 ≤ r) {k f : ℕ} (low : k ≤ r)
    (tiny : 2 * f ≤ r) (threshold : k < r ∨ 3 ≤ f) :
    2 * f * 2 ^ (k - 2 * f + f) < 2 ^ r := by
  by_cases h : 3 ≤ f
  · have t : 2 * f < 2 ^ f := by
      clear tiny threshold
      induction f, h using Nat.le_induction with
      | base => decide
      | succ n hn ih =>
        rw [pow_succ]
        omega
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right t (by positivity))
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have t : 2 * f < 2 ^ (f + 1) := by
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by decide)
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right t (by positivity))
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem large_side (dim : Fintype.card V = 2 ^ r)
    (hr : 15 ≤ r) (few : (holes d).card + 1 ≤ r)
    (pos : ∀ b, 0 ≤ coeff d ⊤ b)
    (ran : ∀ x, x ≠ 0 → d x = 0 ∨ d x = 1 ∨ d x = -1)
    (diag : d 0 = (holes d).card + (1 : ℤ))
    (wide : r / 2 + 1 ≤ (flaws d a).card) :
    8 * 2 ^ r ≤ (flaws d a).card ^ 2 := by
  let F := flaws d a
  have big : 32768 ≤ Fintype.card V := by
    rw [dim]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have zero : 0 ∉ F := by simp [F, flaws]
  have lift {u : ℕ} {A : Finset V} (sub : A ⊆ F)
      (small : A.card ≤ r / 2 + 1) (defect : saving A u) :
      Fintype.card V * (2 ^ u) ^ 2 ≤ 2 * F.card ^ 2 := by
    rw [dim]
    exact many_flaws dim few pos ran diag rfl wide sub small defect
  have h0 : Fintype.card V ≤ 2 * F.card ^ 2 := by
    simpa using lift (empty_subset _) (by simp) (trivial_saving ∅)
  obtain ⟨X, hx, sx, one⟩ := save_one big h0
  have h1 := lift hx (by omega) one
  change Fintype.card V * 4 ≤ 2 * F.card ^ 2 at h1
  obtain ⟨Y, hy, sy, two⟩ := save_two big (by omega) zero
  have h2 := lift hy (by omega) two
  change Fintype.card V * 16 ≤ 2 * F.card ^ 2 at h2
  change 8 * 2 ^ r ≤ F.card ^ 2
  omega

theorem control_flaws (dim : Fintype.card V = 2 ^ r)
    (hr : 15 ≤ r) (few : (holes d).card + 1 ≤ r)
    (pos : ∀ b, 0 ≤ coeff d ⊤ b)
    (ran : ∀ x, x ≠ 0 → d x = 0 ∨ d x = 1 ∨ d x = -1)
    (diag : d 0 = (holes d).card + (1 : ℤ))
    (small : 20 * (flaws d a).card < 3 * r ^ 3) :
    (flaws d a).card = 0 ∨ ((holes d).card + 1 = r ∧ (flaws d a).card ≤ 2) := by
  have tiny : 2 * (flaws d a).card ≤ r := by
    by_contra! fail
    exact (defect_budget hr small).not_ge (large_side dim hr few pos ran diag (by omega))
  by_contra! fail
  let k := (holes d).card + 1
  let f := (flaws d a).card
  obtain ⟨T, sub, c⟩ := exists_subset_card_eq (s := holes d)
      (show k - 2 * f ≤ (holes d).card by unfold k f; omega)
  have tr := spread a pos ran diag sub (Subset.refl (flaws d a))
    (by unfold k f at c; omega)
  rw [dim, c] at tr
  exact (small_side hr few tiny (by omega)).not_ge tr

end
end ThreeWeight.General.IntegralWalsh.Fifteen
