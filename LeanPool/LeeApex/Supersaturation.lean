/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Sharp
public import LeanPool.LeeApex.Falling
public import LeanPool.LeeApex.Moments
public import LeanPool.LeeApex.Counts

/-! The fractional moment, the Sidorenko inequality and injective supersaturation. -/

@[expose] public section

noncomputable section
open Finset
namespace Apex

variable {n t : ℕ} {G : Host n}

/-- The normalized density after deducting the collision contribution. -/
def cutoff (G : Host n) (j : ℕ) : ℝ :=
  (max (120 * (G.card : ℝ) - 84 * j * (n : ℝ) ^ 4) 0) ^ 3 / (n : ℝ) ^ 14

theorem cutoff_density (G : Host n) (hn : 0 < n) (j : ℕ) :
    cutoff G j = (n : ℝ) * (max (120 * (G.card : ℝ) / (n : ℝ) ^ 5 - 84 * j / (n : ℝ)) 0) ^ 3 := by
  have h : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold cutoff
  rw [show 120 * (G.card : ℝ) / (n : ℝ) ^ 5 - 84 * j / (n : ℝ) =
    (120 * (G.card : ℝ) - 84 * j * (n : ℝ) ^ 4) / (n : ℝ) ^ 5 by field_simp]
  conv_rhs => rw [← zero_div ((n : ℝ) ^ 5), max_div_div_right (by positivity : 0 ≤ (n : ℝ) ^ 5)]
  field_simp

private theorem cutoff_nonneg (G : Host n) (j : ℕ) : 0 ≤ cutoff G j := by
  unfold cutoff
  positivity

private theorem normalized_moment (hu : Uniform 5 G) (j : ℕ) :
    (Fintype.card (Fin 9 → Fin n) : ℝ) ^ 2 * (cutoff G j) ^ 3 ≤ (moment G j) ^ 2 := by
  by_cases hn : n = 0
  · subst n
    simp [sq_nonneg]
  have h : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hm := moment_lower G j
  rw [mass_eq G hu] at hm
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, cutoff]
  field_simp
  rw [show (n : ℝ) ^ 4 * 84 * j = 84 * j * (n : ℝ) ^ 4 by ring]
  exact hm

theorem fractional (hu : Uniform 5 G) (j : ℕ) {p : ℝ} (hp : 3 / 2 ≤ p) :
    (n : ℝ) ^ 9 * (cutoff G j) ^ p ≤ ∑ f, ((apices G j f).card : ℝ) ^ p := by
  simpa using moment_power (fun f => (apices G j f).card) (cutoff_nonneg G j)
    (normalized_moment hu j) hp

theorem sidorenko_cone (hu : Uniform 5 G) (ht : 2 ≤ t) :
    (n : ℝ) ^ (9 + t) * (120 * (G.card : ℝ) / (n : ℝ) ^ 5) ^ (3 * t) ≤ (homs G t : ℝ) := by
  have hp : (3 / 2 : ℝ) ≤ (t : ℝ) := by
    have : (2 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  have h := fractional hu 0 hp
  simp only [Real.rpow_natCast] at h
  rw [homs_eq hu (by omega : 0 < t)]
  push_cast
  refine le_trans (le_of_eq ?_) h
  have h₀ : cutoff G 0 = (n : ℝ) * (120 * (G.card : ℝ) / (n : ℝ) ^ 5) ^ 3 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst n
      simp [cutoff]
    rw [cutoff_density G h]
    simp [max_eq_left (by positivity : 0 ≤ 120 * (G.card : ℝ) / (n : ℝ) ^ 5)]
  rw [h₀, pow_add, mul_pow, pow_mul, mul_assoc]

theorem supersaturation (hu : Uniform 5 G) (ht : 2 ≤ t) :
    (n : ℝ) ^ 9 * (∏ i ∈ range t, max (cutoff G 1 - i) 0) ≤ (injections G t : ℝ) := by
  have hs := cutoff_nonneg G 1
  have h := moment_two (fun f => (apices G 1 f).card) hs (normalized_moment hu 1)
  rw [injections_eq hu (by omega : 0 < t), Nat.cast_sum]
  simpa using falling_sum (fun f => (apices G 1 f).card) hs h t ht

end Apex
