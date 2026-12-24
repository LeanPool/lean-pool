/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Witness.High
import Mathlib.Tactic.FieldSimp

/-! # Detection at fixed precision for sufficiently large scales -/

@[expose] public section
noncomputable section

open scoped BigOperators
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Minimax

variable {s : ℕ} {D η κ : ℝ}

theorem exists_precision (s : ℕ) (hD : 0 < D) (hη : 0 < η) (hκ : 0 < κ) :
    ∃ u : ℕ, (2⁻¹ : ℝ) ^ u ≤ κ ^ (2 ^ s) * (η ^ 2 / (16 * D)) := by
  obtain ⟨u, h⟩ := exists_pow_lt_of_lt_one (show 0 < κ ^ (2 ^ s) * (η ^ 2 / (16 * D)) by positivity)
    (show (2⁻¹ : ℝ) < 1 by norm_num)
  exact ⟨u, h.le⟩

theorem pairing_budget (η : ℝ) (hD : 0 < D) : 4 * D * (η ^ 2 / (16 * D)) ≤ η ^ 2 / 4 := by
  exact le_of_eq (by field_simp; ring)

/-- Fixed precision with primes small relative to the long row length. -/
theorem eventual_long (hs : 0 < s) (hD : 0 < D) (hη : 0 < η) (hκ : 0 < κ) :
    ∃ (ρ : ℝ) (C : ℕ), 0 < ρ ∧ 0 < C ∧ ∀ (P H : ℕ), C ≤ P → P ^ 2 ≤ H →
      ∀ W : IntegerWaves, (∀ m : ℕ, 0 < m → Extract.Direct W s m (η ^ 2 / (16 * D)) κ) →
      ∀ S ⊆ primes P, ∀ w : S → ℝ, (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card : ℝ) * w p ≤ D) →
      High W S (P * H) w (joinOrder s) η ρ := by
  obtain ⟨A, _, h⟩ := long_high hs
  obtain ⟨u, hu⟩ := exists_precision s hD hη hκ
  refine ⟨(2⁻¹ : ℝ) ^ (A * (u + 1)), 2 ^ (A * (u + 1)), by positivity, by positivity, ?_⟩
  intro P H hp hh W hd S hS w hw hcap
  have hP : 0 < P := lt_of_lt_of_le (by positivity) hp
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hh
  rw [sq] at hh
  exact h hp ((Nat.mul_le_mul_right P hp).trans hh) hS hD hw hcap (by positivity)
    hκ hu (hd H hH) (pairing_budget η hD)

/-- Fixed precision with primes large relative to the short row length. -/
theorem eventual_short (hs : 0 < s) (hD : 0 < D) (hη : 0 < η) (hκ : 0 < κ) :
    ∃ (ρ : ℝ) (C : ℕ), 0 < ρ ∧ 0 < C ∧ ∀ (P H : ℕ), C ≤ H → H ^ 2 ≤ P →
      ∀ W : IntegerWaves, (∀ m : ℕ, 0 < m → Extract.Direct W s m (η ^ 2 / (16 * D)) κ) →
      ∀ S ⊆ primes P, ∀ w : S → ℝ, (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card : ℝ) * w p ≤ D) →
      High W S (P * H) w (joinOrder (2 ^ s)) η ρ := by
  obtain ⟨A, _, h⟩ := short_high hs
  obtain ⟨u, hu⟩ := exists_precision s hD hη hκ
  refine ⟨(2⁻¹ : ℝ) ^ (A * (u + 1)), 2 ^ (A * (u + 1) ^ 2), by positivity, by positivity, ?_⟩
  intro P H hh hp W hd S hS w hw hcap
  have hH : 2 ^ (A * (u + 1)) ≤ H := (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left A (show u + 1 ≤ (u + 1) ^ 2 by
      rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)))).trans hh
  rw [sq] at hp
  exact h hH ((Nat.mul_le_mul_right H hh).trans hp) hS hD hw hcap (by positivity)
    hκ hu (hd _ (by unfold shortLength; positivity)) (pairing_budget η hD)

end Chowla.Witness
