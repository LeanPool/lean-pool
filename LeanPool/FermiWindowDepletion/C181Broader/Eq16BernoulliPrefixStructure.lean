/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Eq16 Bernoulli Prefix Structure -/

public section
open Polynomial

namespace C181Broader

/-- The actual finite prefix of the Eq. (16) Bernoulli spectral product.
The coefficient is with respect to the count PGF variable, not the factorial
moment variable. The endpoint `p i = 1` shifts the support. -/
@[expose] noncomputable def eq16BernoulliPrefix (p : ℕ → ℝ) (n : ℕ) : Polynomial ℝ :=
  ∏ i ∈ Finset.range n, (C (1 - p i) + C (p i) * X)

private theorem eq16_prefix_step_zero (P : Polynomial ℝ) (b : ℝ) :
    ((C (1 - b) + C b * X) * P).coeff 0 = (1 - b) * P.coeff 0 := by
  simp only [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul_zero, mul_zero, add_zero]

private theorem eq16_prefix_step_succ (P : Polynomial ℝ) (b : ℝ) (k : ℕ) :
    ((C (1 - b) + C b * X) * P).coeff (k + 1) =
      (1 - b) * P.coeff (k + 1) + b * P.coeff k := by
  simp only [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul]

private theorem eq16_positive_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < a + b ↔ 0 < a ∨ 0 < b := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨hn₁, hn₂⟩ := not_or.mp hn
    exact (not_lt_of_ge (add_nonpos (le_of_not_gt hn₁) (le_of_not_gt hn₂))) h
  · rintro (h | h)
    · exact add_pos_of_pos_of_nonneg h hb
    · exact add_pos_of_nonneg_of_pos ha h

private theorem eq16_prefix_step_support (P : Polynomial ℝ) (b : ℝ)
    (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1)
    (hn : ∀ k : ℕ, 0 ≤ P.coeff k) {l u : ℕ} (hlu : l ≤ u)
    (hs : ∀ k : ℕ, 0 < P.coeff k ↔ l ≤ k ∧ k ≤ u) :
    ∃ l' u' : ℕ, l' ≤ u' ∧ ∀ k : ℕ,
      0 < ((C (1 - b) + C b * X) * P).coeff k ↔ l' ≤ k ∧ k ≤ u' := by
  by_cases hb : b = 0
  · subst b
    refine ⟨l, u, hlu, ?_⟩
    intro k
    simpa only [sub_zero, map_one, map_zero, zero_mul, add_zero, one_mul] using hs k
  by_cases hb' : b = 1
  · subst b
    refine ⟨l + 1, u + 1, by omega, ?_⟩
    intro k
    cases k with
    | zero =>
      rw [eq16_prefix_step_zero]
      simp
    | succ k =>
      rw [eq16_prefix_step_succ]
      simpa only [sub_self, zero_mul, one_mul, zero_add, Nat.add_le_add_iff_right] using hs k
  have hbpos : 0 < b := lt_of_le_of_ne hb₀ (Ne.symm hb)
  have hap : 0 < 1 - b := sub_pos.mpr (lt_of_le_of_ne hb₁ hb')
  refine ⟨l, u + 1, by omega, ?_⟩
  intro k
  cases k with
  | zero =>
    rw [eq16_prefix_step_zero, mul_pos_iff_of_pos_left hap, hs]
    omega
  | succ k =>
    rw [eq16_prefix_step_succ, eq16_positive_add _ _
      (mul_nonneg hap.le (hn _)) (mul_nonneg hb₀ (hn _)),
      mul_pos_iff_of_pos_left hap, mul_pos_iff_of_pos_left hbpos, hs, hs]
    omega

private theorem eq16_prefix_step_logConcave (P : Polynomial ℝ) (b : ℝ)
    (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1)
    (hn : ∀ k : ℕ, 0 ≤ P.coeff k)
    (hc : ∀ k : ℕ, P.coeff k * P.coeff (k + 2) ≤ P.coeff (k + 1)^2)
    {l u : ℕ} (hs : ∀ k : ℕ, 0 < P.coeff k ↔ l ≤ k ∧ k ≤ u) :
    ∀ k : ℕ, let Q := (C (1 - b) + C b * X) * P
      Q.coeff k * Q.coeff (k + 2) ≤ Q.coeff (k + 1)^2 := by
  intro k
  dsimp only
  have ha : 0 ≤ 1 - b := sub_nonneg.mpr hb₁
  cases k with
  | zero =>
    rw [eq16_prefix_step_zero, eq16_prefix_step_succ _ _ 1, eq16_prefix_step_succ _ _ 0]
    have h₁ := mul_nonneg (sq_nonneg (1-b)) (sub_nonneg.mpr (hc 0))
    have h₂ := mul_nonneg (mul_nonneg ha hb₀) (mul_nonneg (hn 0) (hn 1))
    have h₃ := mul_nonneg (sq_nonneg b) (sq_nonneg (P.coeff 0))
    nlinarith only [h₁, h₂, h₃]
  | succ k =>
    rw [show k.succ + 2 = (k + 2) + 1 by omega,
      show k.succ + 1 = (k + 1) + 1 by omega,
      eq16_prefix_step_succ, eq16_prefix_step_succ, eq16_prefix_step_succ]
    have hm : P.coeff k * P.coeff (k + 3) ≤ P.coeff (k + 1) * P.coeff (k + 2) := by
      by_cases h₀ : 0 < P.coeff k
      · by_cases h₃ : 0 < P.coeff (k + 3)
        · have hl := (hs k).1 h₀
          have hu := (hs (k + 3)).1 h₃
          have h₁ := (hs (k + 1)).2 (by omega)
          have h₂ := (hs (k + 2)).2 (by omega)
          apply le_of_mul_le_mul_right _ (mul_pos h₁ h₂)
          calc
            _ = (P.coeff k * P.coeff (k + 2)) * (P.coeff (k + 1) * P.coeff (k + 3)) := by ring
            _ ≤ P.coeff (k + 1)^2 * P.coeff (k + 2)^2 :=
              mul_le_mul (hc k) (hc (k + 1)) (mul_nonneg (hn _) (hn _)) (sq_nonneg _)
            _ = _ := by ring
        · rw [le_antisymm (le_of_not_gt h₃) (hn _), mul_zero]
          exact mul_nonneg (hn _) (hn _)
      · rw [le_antisymm (le_of_not_gt h₀) (hn _), zero_mul]
        exact mul_nonneg (hn _) (hn _)
    have h₁ := mul_nonneg (sq_nonneg (1-b)) (sub_nonneg.mpr (hc (k + 1)))
    have h₂ := mul_nonneg (mul_nonneg ha hb₀) (sub_nonneg.mpr hm)
    have h₃ := mul_nonneg (sq_nonneg b) (sub_nonneg.mpr (hc k))
    nlinarith only [h₁, h₂, h₃]

/-- Nonnegative finite prefix masses, their exact interval support, and discrete
log-concavity. This does not identify the prefix approximation with the
infinite original count law. The latter is a separate Eq. (16) argument. -/
theorem eq16_bernoulli_prefix_structure (p : ℕ → ℝ) (n : ℕ)
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1) :
    let P := eq16BernoulliPrefix p n
    (∀ k : ℕ, 0 ≤ P.coeff k) ∧
    (∃ l u : ℕ, l ≤ u ∧ ∀ k : ℕ, 0 < P.coeff k ↔ l ≤ k ∧ k ≤ u) ∧
    ∀ k : ℕ, P.coeff k * P.coeff (k + 2) ≤ P.coeff (k + 1)^2 := by
  induction n with
  | zero =>
    simp only [eq16BernoulliPrefix, Finset.range_zero, Finset.prod_empty]
    refine ⟨?_, ⟨0, 0, le_rfl, ?_⟩, ?_⟩
    · intro k
      by_cases h : k = 0 <;> simp [coeff_one, h]
    · intro k
      by_cases h : k = 0 <;> simp [coeff_one, h]
    · intro k
      have h : k + 2 ≠ 0 := by omega
      simp only [coeff_one, ite_eq_right h, mul_zero]
      exact sq_nonneg _
  | succ n ih =>
    dsimp only at ih ⊢
    simp only [eq16BernoulliPrefix, Finset.prod_range_succ_comm]
    obtain ⟨hn, ⟨l, u, hlu, hs⟩, hc⟩ := ih
    let b := p n
    have ha : 0 ≤ 1 - b := sub_nonneg.mpr (hp₁ n)
    refine ⟨?_, eq16_prefix_step_support _ b (hp₀ n) (hp₁ n) hn hlu hs,
      eq16_prefix_step_logConcave _ b (hp₀ n) (hp₁ n) hn hc hs⟩
    intro k
    cases k with
    | zero =>
      rw [eq16_prefix_step_zero]
      exact mul_nonneg ha (hn _)
    | succ k =>
      rw [eq16_prefix_step_succ]
      exact add_nonneg (mul_nonneg ha (hn _)) (mul_nonneg (hp₀ n) (hn _))

end C181Broader
