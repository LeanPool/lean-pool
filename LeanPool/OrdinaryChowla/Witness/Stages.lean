/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Witness.High

/-! # The two branches at every stage H = H₀ Pʲ -/

@[expose] public section
noncomputable section

open scoped BigOperators
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Minimax

variable {s : ℕ}

/-- The full-interval order on stage j, for local order s. -/
def stageOrder (s j : ℕ) : ℕ :=
  if j = 0 then joinOrder (2 ^ s) else joinOrder s

theorem stageOrder_ge_two (hs : 2 ≤ s) (j : ℕ) : 2 ≤ stageOrder s j := by
  unfold stageOrder
  split
  · exact joinOrder_ge_two (by
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) hs
      omega)
  · exact joinOrder_ge_two hs

theorem weaker {W : IntegerWaves} {S : Finset ℕ} {N k : ℕ} {w : S → ℝ} {η ρ ρ' : ℝ}
    (h : High W S N w k η ρ) (hr : ρ' ≤ ρ) : High W S N w k η ρ' :=
  fun v hv B hB hc => hr.trans (h v hv B hB hc)

/-- One bound works at every stage. The row length H is written explicitly
    to allow the use of either factorization in a dependent type. -/
theorem high_stages (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u P H H₀ j : ℕ} {W : IntegerWaves} {D δ τ η : ℝ}
      {S : Finset ℕ} {w : S → ℝ},
      H = H₀ * P ^ j → 2 ^ (C * (u + 1) ^ 2) ≤ H₀ → H₀ ^ 2 ≤ P →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card : ℝ) * w p ≤ D) →
      0 ≤ δ → 0 < τ → (2⁻¹ : ℝ) ^ u ≤ τ ^ (2 ^ s) * δ →
      (∀ M, 0 < M → Extract.Direct W s M δ τ) → 4 * D * δ ≤ η ^ 2 / 4 →
      High W S (P * H) w (stageOrder s j) η ((2⁻¹ : ℝ) ^ (C * (u + 1))) := by
  obtain ⟨A, hA, hshort⟩ := short_high hs
  obtain ⟨B, _, hlong⟩ := long_high hs
  let C := max A B
  refine ⟨C, lt_of_lt_of_le hA (le_max_left _ _), ?_⟩
  intro u P H H₀ j W D δ τ η S w hh hh₀ hp hS hD hw hcap hδ hτ hcost hd he
  have hH₀ : 0 < H₀ := lt_of_lt_of_le (by positivity) hh₀
  have hP : 0 < P := lt_of_lt_of_le (by positivity) hp
  have hc : 2 ^ (C * (u + 1)) ≤ H₀ := (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left C (show u + 1 ≤ (u + 1) ^ 2 by
      rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)))).trans hh₀
  rw [sq] at hp
  by_cases hj : j = 0
  · rw [stageOrder, ite_eq_left hj]
    rw [hj, pow_zero, mul_one] at hh
    subst H
    have ha : A * (u + 1) ≤ C * (u + 1) := Nat.mul_le_mul_right _ (le_max_left _ _)
    have hh' : 2 ^ (A * (u + 1)) ≤ H₀ := (Nat.pow_le_pow_right (by decide) ha).trans hc
    have hp' : 2 ^ (A * (u + 1) ^ 2) * H₀ ≤ P :=
      (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right _ (le_max_left _ _))).trans hh₀)).trans hp
    exact weaker (hshort hh' hp' hS hD hw hcap hδ hτ hcost
      (hd _ (by unfold shortLength; positivity)) he)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) ha)
  · rw [stageOrder, ite_eq_right hj]
    have hb : B * (u + 1) ≤ C * (u + 1) := Nat.mul_le_mul_right _ (le_max_right _ _)
    have hh' : 2 ^ (B * (u + 1)) ≤ H₀ := (Nat.pow_le_pow_right (by decide) hb).trans hc
    have hp' := hh'.trans ((Nat.le_mul_of_pos_right H₀ hH₀).trans hp)
    have hu : P ≤ P ^ j := by
      simpa only [pow_one] using Nat.pow_le_pow_right hP (show 1 ≤ j by omega)
    have hH : 2 ^ (B * (u + 1)) * P ≤ H := (Nat.mul_le_mul hh' hu).trans_eq hh.symm
    exact weaker (hlong hp' hH hS hD hw hcap hδ hτ hcost
      (hd _ (lt_of_lt_of_le (by positivity) hH)) he)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hb)

end Chowla.Witness
