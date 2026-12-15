/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.RationalGridLaw

/-!
# Rational Log Score
-/

@[expose] public section

namespace Agafonov.LetterDistribution
open Filter Topology
open scoped BigOperators ENNReal
noncomputable section

open Classical in
/-- Expected base-two log payoff against reference alpha when using wager beta. -/
def logScore {b : ℕ} (μ β α : LetterDistribution b) : ℝ :=
  (∑ a, μ.prob a * Real.log (β.prob a / α.prob a)) / Real.log 2

open Classical in
theorem klBits_ne_top_of_fullSupport_right {b : ℕ} (μ α : LetterDistribution b)
    (hα : α.FullSupport) : μ.klBits α ≠ ∞ := by
  rw [μ.klBits_of_fullSupport_right α hα]
  exact ENNReal.ofReal_ne_top

open Classical in
/-- Exact score identity, including zero empirical coordinates. -/
theorem logScore_eq_KL_sub {b : ℕ} (μ β α : LetterDistribution b)
    (hβ : β.FullSupport) (hα : α.FullSupport) :
    μ.logScore β α = (μ.klBits α).toReal - (μ.klBits β).toReal := by
  rw [μ.klBits_finite_value α (μ.klBits_ne_top_of_fullSupport_right α hα),
    μ.klBits_finite_value β (μ.klBits_ne_top_of_fullSupport_right β hβ),
    ← sub_div, ← Finset.sum_sub_distrib]
  unfold logScore
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  by_cases hm : μ.prob a = 0
  · simp [hm]
  · rw [Real.log_div (ne_of_gt (hβ a)) (ne_of_gt (hα a)),
      Real.log_div hm (ne_of_gt (hα a)), Real.log_div hm (ne_of_gt (hβ a))]
    ring

open Classical in
/-- Uniform grid approximation loss in bits. -/
def gridError (b N : ℕ) : ℝ := Real.log (((N : ℝ)+b)/N) / Real.log 2

open Classical in
theorem gridKL_le_error {b : ℕ} (hb : 0 < b) (μ : LetterDistribution b)
    (N : ℕ) (hN : 0 < N) :
    (μ.klBits (rationalGridLaw hb N (μ.gridIndex N))).toReal ≤ gridError b N := by
  let β := rationalGridLaw hb N (μ.gridIndex N)
  have hβ := rationalGridLaw_fullSupport hb N (μ.gridIndex N)
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hd : (0 : ℝ) < (N : ℝ)+b := by positivity
  have hp (a : Fin b) : μ.prob a * Real.log (μ.prob a / β.prob a) ≤
      μ.prob a * Real.log (((N : ℝ)+b)/N) := by
    by_cases hz : μ.prob a = 0
    · simp [hz]
    · have hm : 0 < μ.prob a := lt_of_le_of_ne (μ.nonneg a) (Ne.symm hz)
      have hlo := μ.rationalGridLaw_lower hb N hN a
      have hr : μ.prob a / β.prob a ≤ ((N : ℝ)+b)/N := by
        apply (div_le_div_iff₀ (hβ a) hn).mpr
        have h := (div_le_iff₀ hd).mp hlo
        nlinarith
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hm (hβ a)) hr) (μ.nonneg a)
  rw [μ.klBits_finite_value _ (μ.klBits_ne_top_of_fullSupport_right _ hβ)]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hp a)
  simpa only [← Finset.sum_mul, μ.sum_eq_one, one_mul] using hs

open Classical in
theorem gridError_tendsto_zero (b : ℕ) :
    Tendsto (fun n : ℕ => gridError b (n+1)) atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (b : ℝ)).comp (tendsto_add_atTop_nat 1)
  have hr : Tendsto (fun n : ℕ => (((n+1 : ℕ) : ℝ)+b)/(n+1)) atTop (𝓝 1) := by
    have he (n : ℕ) : (((n+1 : ℕ) : ℝ)+b)/(n+1) = 1+(b : ℝ)/(n+1) := by
      rw [add_div]
      have hn : (n : ℝ)+1 ≠ 0 := by positivity
      simp [hn]
    simp only [he]
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add h
  simpa only [gridError, Real.log_one, zero_div, Nat.cast_add, Nat.cast_one] using
    (hr.log (by norm_num)).div_const (Real.log 2)

open Classical in
/-- One finite positive rational family uniformly approximates all probability
laws in expected score. The chosen family size is independent of the empirical law. -/
theorem exists_finite_rational_score_cover {b : ℕ} (hb : 0 < b)
    (α : LetterDistribution b) (hα : α.FullSupport) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ μ : LetterDistribution b, ∃ j : Fin b → Fin (N+1),
      (μ.klBits α).toReal - ε < μ.logScore (rationalGridLaw hb N j) α := by
  obtain ⟨n, hn⟩ := ((gridError_tendsto_zero b).eventually (gt_mem_nhds hε)).exists
  refine ⟨n+1, Nat.succ_pos _, fun μ => ⟨μ.gridIndex (n+1), ?_⟩⟩
  rw [μ.logScore_eq_KL_sub _ α (rationalGridLaw_fullSupport hb _ _) hα]
  have he := gridKL_le_error hb μ (n+1) (Nat.succ_pos _)
  linarith

open Classical in
/-- Infinite pigeonhole selects one fixed positive rational law on infinitely
many good empirical prefixes. This asserts no eventual or strong success. -/
theorem exists_frequent_rational_score {b : ℕ} (hb : 0 < b)
    (α : LetterDistribution b) (hα : α.FullSupport) (μ : ℕ → LetterDistribution b)
    (r ε : ℝ) (hε : 0 < ε)
    (hf : ∃ᶠ n in atTop, r + ε < ((μ n).klBits α).toReal) :
    ∃ β : LetterDistribution b, β.FullSupport ∧
      (∀ a, ∃ q : ℚ, (q : ℝ) = β.prob a) ∧
      ∃ᶠ n in atTop, r < (μ n).logScore β α := by
  obtain ⟨N, _, hN⟩ := exists_finite_rational_score_cover hb α hα ε hε
  have hg : ∃ᶠ n in atTop, ∃ j : Fin b → Fin (N+1),
      r < (μ n).logScore (rationalGridLaw hb N j) α := by
    apply hf.mono
    intro n hn
    obtain ⟨j, hj⟩ := hN (μ n)
    exact ⟨j, by linarith⟩
  obtain ⟨j, hj⟩ := Filter.frequently_exists.mp hg
  exact ⟨rationalGridLaw hb N j, rationalGridLaw_fullSupport hb N j,
    rationalGridLaw_rational hb N j, hj⟩

end
end Agafonov.LetterDistribution
