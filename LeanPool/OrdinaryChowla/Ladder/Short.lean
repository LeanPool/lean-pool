/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ladder.Theta
public import LeanPool.OrdinaryChowla.Ladder.Stage

/-! # Size and reciprocal mass of a narrow band -/

@[expose] public section
noncomputable section
open Filter Finset

namespace Chowla.Ladder
open Levels Levels.Band

/-- Half-open band at an integer lower endpoint and real log-width. -/
def strip (x : ℕ) (ξ : ℝ) : Finset ℕ :=
  (Ico x (2 * x)).filter (fun p => Nat.Prime p ∧ (p : ℝ) < x * (2 : ℝ) ^ ξ)

/-- Dyadic strip at the small-prime levels. -/
def row (ξ : ℝ) (k : ℕ) := strip (2 ^ k) ξ

variable {ξ X : ℝ} {P : Finset ℕ} {x k j : ℕ}

theorem mem_strip (hξ : ξ ≤ 1) {p : ℕ} :
    p ∈ strip x ξ ↔ Nat.Prime p ∧ (x : ℝ) ≤ p ∧ (p : ℝ) < x * (2 : ℝ) ^ ξ := by
  rw [strip, mem_filter, mem_Ico]
  constructor
  · rintro ⟨⟨hl, _⟩, hp, hu⟩
    exact ⟨hp, by exact_mod_cast hl, hu⟩
  · rintro ⟨hp, hl, hu⟩
    have hpow : (2 : ℝ) ^ ξ ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hξ
    have h₁ := hu.trans_le (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg x))
    rw [mul_comm] at h₁
    exact ⟨⟨by exact_mod_cast hl, by exact_mod_cast h₁⟩, hp, hu⟩

theorem mem_row (hξ : ξ ≤ 1) {p : ℕ} :
    p ∈ row ξ k ↔ Nat.Prime p ∧ (2 : ℝ) ^ k ≤ p ∧ (p : ℝ) < (2 : ℝ) ^ k * (2 : ℝ) ^ ξ := by
  rw [row, mem_strip hξ]
  push_cast
  rfl

theorem strip_prime (x : ℕ) (ξ : ℝ) (p : ℕ) (h : p ∈ strip x ξ) : Nat.Prime p :=
  (mem_filter.mp h).2.1

theorem strip_dyadic (x : ℕ) (ξ : ℝ) (p : ℕ) (h : p ∈ strip x ξ) :
    x ≤ p ∧ p < 2 * x := mem_Ico.mp (mem_filter.mp h).1

theorem row_range (hξ : ξ ≤ 1) (hn : (row ξ k).Nonempty) :
    Narrow (row ξ k) k ξ :=
  ⟨strip_prime _ _, hn, fun _ h => ((mem_row hξ).mp h).2⟩

theorem row_full (hξ : ξ ≤ 1) (k : ℕ) : Full (row ξ k) k ξ :=
  fun _ hp hl hu => (mem_row hξ).mpr ⟨hp, hl, hu⟩

theorem row_disjoint (ξ : ℝ) (hne : k ≠ j) : Disjoint (row ξ k) (row ξ j) := by
  refine disjoint_left.mpr fun p hk hj => ?_
  obtain ⟨hk, hk'⟩ := strip_dyadic _ _ p hk
  obtain ⟨hj, hj'⟩ := strip_dyadic _ _ p hj
  rcases lt_or_gt_of_ne hne with h|h
  · have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show k + 1 ≤ j from h)
    rw [pow_succ'] at ht
    omega
  · have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show j + 1 ≤ k from h)
    rw [pow_succ'] at ht
    omega

theorem strip_card (x : ℕ) (ξ : ℝ) : (strip x ξ).card ≤ x := by
  have hc := card_le_card (show strip x ξ ⊆ Ico x (2 * x) from filter_subset ..)
  rw [Nat.card_Ico] at hc
  omega

theorem strip_upper (hx : 0 < x) (ξ : ℝ) : mass (strip x ξ) ≤ 1 := by
  calc
    _ ≤ ∑ _ ∈ strip x ξ, 1 / (x : ℝ) := sum_le_sum fun p h =>
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (strip_dyadic _ _ _ h).1)
    _ = ((strip x ξ).card : ℝ) / x := by simp [div_eq_mul_inv]
    _ ≤ _ := (div_le_one (by positivity)).mpr (by exact_mod_cast strip_card x ξ)

/-- A cardinality bound implies a lower mass estimate. -/
theorem mass_lower (hx : 1 < X)
    (hr : ∀ p ∈ P, Nat.Prime p ∧ (p : ℝ) ≤ 2 * X)
    (hc : X * ξ ≤ 32 * (P.card : ℝ) * Real.log X) :
    ξ / (64 * Real.log X) ≤ mass P := by
  have hx' : 0 < X := by linarith
  have hl := Real.log_pos hx
  calc
    _ ≤ (P.card : ℝ) / (2 * X) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    _ = ∑ _ ∈ P, 1 / (2 * X) := by simp [div_eq_mul_inv]
    _ ≤ _ := sum_le_sum fun p h =>
      one_div_le_one_div_of_le (by exact_mod_cast (hr p h).1.pos) (hr p h).2

/-- Pointwise statement supplied on every sufficiently large dyadic
endpoint, uniformly in the width. -/
def CountAt (X : ℝ) : Prop :=
  ∀ (ξ : ℝ) (P : Finset ℕ), 100 / (Real.log X) ^ 2 ≤ ξ → ξ ≤ 1 →
    (∀ p : ℕ, Nat.Prime p → X < p → (p : ℝ) < X * (2 : ℝ) ^ ξ → p ∈ P) →
    X * ξ ≤ 32 * (P.card : ℝ) * Real.log X

theorem strip_lower (hx : 1 < (x : ℝ)) (hc : CountAt x)
    (hξ : ξ ≤ 1) (hl : 100 / (Real.log (x : ℝ)) ^ 2 ≤ ξ) :
    ξ / (64 * Real.log (x : ℝ)) ≤ mass (strip x ξ) := by
  refine mass_lower hx ?_ (hc ξ _ hl hξ fun p hp h₁ h₂ =>
    (mem_strip hξ).mpr ⟨hp, h₁.le, h₂⟩)
  exact fun p hm => ⟨strip_prime _ _ _ hm, by exact_mod_cast (strip_dyadic _ _ _ hm).2.le⟩

theorem nonempty_of_mass_pos (hm : 0 < mass P) : P.Nonempty := by
  by_contra he
  simp [mass, not_nonempty_iff_eq_empty.mp he] at hm

end Chowla.Ladder
