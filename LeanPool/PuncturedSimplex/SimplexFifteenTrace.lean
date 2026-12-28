/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexFifteenPigeon
public import LeanPool.PuncturedSimplex.SimplexCharge
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The dimension of a set of flipped columns controls the number of all flips. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh.Fifteen
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

variable {d : V → ℤ} {a : Form V} {A G : Finset V} {D : ℕ}

/-- A span containing A flaws costs at least 2|A| minus the number
of holes. Unlike unit-debit bounds this retains the whole surplus. -/
theorem trace_loss (pos : ∀ b, 0 ≤ coeff d ⊤ b)
    (ran : ∀ x, x ≠ 0 → d x = 0 ∨ d x = 1 ∨ d x = -1)
    (diag : d 0 = (holes d).card + (1 : ℤ))
    (sub : A ⊆ flaws d a) (inc : ∀ x ∈ A, x ∈ flipHull G)
    (enough : D + (holes d).card ≤ 2 * A.card) :
    D * Fintype.card V ≤ 2 * (flaws d a).card * 2 ^ G.card := by
  classical
  let U := flipHull G
  have fr : A.card ≤ ((inner U).filter fun x => x ∈ flaws d a).card := by
    exact card_le_card fun x hx => mem_filter.mpr ⟨(in_inner U x).mpr (inc _ hx), sub hx⟩
  have sm : Fintype.card U ≤ 2 ^ G.card := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    exact Nat.pow_le_pow_right (by decide : (2 : ℕ) > 0) (finrank_span_finset_le_card _)
  have charge : ∑ x ∈ inner U, d x * spin (a x) ≤ (Fintype.card U : ℤ) - D := by
    rw [trace_debit a ran diag _ (by simp), inner_count]
    omega
  have h := (lower_trace pos a U).trans
    (mul_le_mul_of_nonneg_left charge (by positivity))
  have e := walsh_debit a ran diag
  have p : (D : ℤ) * Fintype.card V ≤ 2 * (flaws d a).card * (Fintype.card U : ℤ) := by
    have u := congrArg (fun t : ℤ => t * Fintype.card U) e
    linarith only [h, u]
  apply le_trans _ (Nat.mul_le_mul_left _ sm)
  exact_mod_cast p

private theorem parity_room {r j D : ℕ} (target : j = r / 2 + 1) (cost : D = 2 * j + 1 - r) :
    2 * (2 ^ j) ^ 2 ≤ D ^ 2 * 2 ^ r := by
  rw [sq (2 ^ j), ← pow_add]
  rcases (show (j + j = r + 1 ∧ D = 2) ∨ (j + j = r + 2 ∧ D = 3) by omega) with ⟨e, h⟩ | ⟨e, h⟩
  · rw [e, h, pow_add]
    omega
  · rw [e, h, pow_add]
    omega

theorem count_lift {r f j u D : ℕ} (target : j = r / 2 + 1) (cost : D = 2 * j + 1 - r)
    (loss : D * 2 ^ r * 2 ^ u ≤ 2 * f * 2 ^ j) :
    2 ^ r * (2 ^ u) ^ 2 ≤ 2 * f ^ 2 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * (2 ^ j) ^ 2 by positivity)
  calc
    _ ≤ D ^ 2 * 2 ^ r * (2 ^ r * (2 ^ u) ^ 2) :=
      Nat.mul_le_mul_right _ (parity_room target cost)
    _ = (D * 2 ^ r * 2 ^ u) * (D * 2 ^ r * 2 ^ u) := by ring
    _ ≤ (2 * f * 2 ^ j) * (2 * f * 2 ^ j) := Nat.mul_self_le_mul_self loss
    _ = _ := by ring

/-- Each extra saved dimension quadruples the lower bound on |F|². -/
theorem many_flaws {r j u : ℕ}
    (dim : Fintype.card V = 2 ^ r) (few : (holes d).card + 1 ≤ r)
    (pos : ∀ b, 0 ≤ coeff d ⊤ b)
    (ran : ∀ x, x ≠ 0 → d x = 0 ∨ d x = 1 ∨ d x = -1)
    (diag : d 0 = (holes d).card + (1 : ℤ))
    (target : j = r / 2 + 1) (wide : j ≤ (flaws d a).card)
    (sub : A ⊆ flaws d a) (small : A.card ≤ j) (defect : saving A u) :
    2 ^ r * (2 ^ u) ^ 2 ≤ 2 * (flaws d a).card ^ 2 := by
  obtain ⟨Y, inc, Ysub, size⟩ := exists_subsuperset_card_eq sub small wide
  obtain ⟨G, w, g⟩ := extend_saving defect inc
  have tr := trace_loss pos ran diag Ysub g (D := 2 * j + 1 - r) (by omega)
  rw [dim] at tr
  apply count_lift target rfl
  have t := Nat.mul_le_mul_right (2 ^ u) tr
  rw [mul_assoc (2 * (flaws d a).card), ← pow_add] at t
  exact t.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

end
end ThreeWeight.General.IntegralWalsh.Fifteen
