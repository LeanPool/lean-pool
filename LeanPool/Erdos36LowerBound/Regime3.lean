/-
Copyright (c) 2026 The Erdos36LowerBound Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nakamoto Umaru
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
-/

module

public import LeanPool.Erdos36LowerBound.Embedding

/-!
# Regime III: Moser Variance Lower Bound ($\mu_f \ge 11/50$)

For any balanced partition $(A, B)$ with $\mu_f \ge \frac{11}{50}$, the Moser variance inequality
$M \ge (8 - 24\mu_f^2)^{-1/2}$ immediately implies
$M > 0.3824 > 0.380580$.
-/

@[expose] public section

open MeasureTheory Set

namespace Erdos36

private lemma integral_extend_of_support {f : ℝ → ℝ} (hf : Continuous f) {R : ℝ} (hR : 2 ≤ R)
    (hsupp : ∀ t, 2 ≤ |t| → f t = 0) :
    ∫ t in (-R)..R, f t = ∫ t in (-2 : ℝ)..2, f t := by
  have h1 : ∫ t in (-R)..R, f t = (∫ t in (-R)..(-2), f t) + ∫ t in (-2 : ℝ)..R, f t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
  have h2 : ∫ t in (-2 : ℝ)..R, f t = (∫ t in (-2 : ℝ)..2, f t) + ∫ t in (2 : ℝ)..R, f t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
  have hz1 : ∫ t in (-R)..(-2), f t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro t ht
      rw [Set.uIcc_of_le (by linarith)] at ht
      exact hsupp t (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])
  have hz2 : ∫ t in (2 : ℝ)..R, f t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro t ht
      rw [Set.uIcc_of_le hR] at ht
      exact hsupp t (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1])
  linarith

/-- Moser's variance inequality: $M^2 (8 - 24\mu_f^2) \ge 1$ for every balanced partition. -/
theorem moser_variance_ineq {N : ℕ} (hN : 1 ≤ N) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (hcard : A.card = B.card) :
    1 ≤ ((MaxOverlap A B : ℝ) / (N : ℝ)) ^ 2 * (8 - 24 * (muF N A) ^ 2) := by
  set M : ℝ := (MaxOverlap A B : ℝ) / (N : ℝ)
  set μ : ℝ := muF N A
  have hL_cont : Continuous (Lambda N A B) := continuous_Lambda N A B
  have hM_pos : 0 < M := by
    have h1 : (1 : ℝ) ≤ ∫ t in (-2 : ℝ)..2, M := by
      rw [← integral_Lambda_eq_one hN hdisj hunion hcard]
      exact intervalIntegral.integral_mono_on (by norm_num) (hL_cont.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (fun t _ => Lambda_le_maxOverlap_div hN A B t)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  set L : ℝ := 1 / (2 * M)
  have hL_pos : 0 < L := by positivity
  set R : ℝ := max 2 (2 * |μ| + L) + 1
  have hR_ge2 : 2 ≤ R := by
    have : 2 ≤ max 2 (2 * |μ| + L) := le_max_left _ _
    linarith
  have hR_lo : -R < 2 * μ - L := by
    have h1 : 2 * |μ| + L ≤ max 2 (2 * |μ| + L) := le_max_right _ _
    have h2 : -|μ| ≤ μ := neg_abs_le μ
    linarith
  have hR_hi : 2 * μ + L ≤ R := by
    have h1 : 2 * |μ| + L ≤ max 2 (2 * |μ| + L) := le_max_right _ _
    have h2 : μ ≤ |μ| := le_abs_self μ
    linarith
  have hvar : ∫ t in (-2 : ℝ)..2, (t - 2 * μ) ^ 2 * Lambda N A B t = 2 / 3 - 2 * μ ^ 2 := by
    have heq : (fun t => (t - 2 * μ) ^ 2 * Lambda N A B t) =
        fun t => (t ^ 2 * Lambda N A B t - 4 * μ * (t * Lambda N A B t)) +
                 4 * μ ^ 2 * Lambda N A B t := by ext t; ring
    have hi1 : IntervalIntegrable (fun t => t ^ 2 * Lambda N A B t) volume (-2) 2 :=
      ((continuous_pow 2).mul hL_cont).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t => 4 * μ * (t * Lambda N A B t)) volume (-2) 2 :=
      (continuous_const.mul (continuous_id.mul hL_cont)).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun t => 4 * μ ^ 2 * Lambda N A B t) volume (-2) 2 :=
      (continuous_const.mul hL_cont).intervalIntegrable _ _
    rw [heq, intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_t_sq_mul_Lambda hN hdisj hunion hcard,
      integral_t_mul_Lambda hN hdisj hunion hcard,
      integral_Lambda_eq_one hN hdisj hunion hcard]
    ring
  let gL : ℝ → ℝ := fun t => ((t - 2 * μ) ^ 2 - L ^ 2) * Lambda N A B t
  let gR : ℝ → ℝ :=
    (Set.Ioc (2 * μ - L) (2 * μ + L)).indicator (fun t => ((t - 2 * μ) ^ 2 - L ^ 2) * M)
  have hgL_cont : Continuous gL := by
    refine (((continuous_id.sub continuous_const).pow 2).sub continuous_const).mul hL_cont
  have hgR_int : IntervalIntegrable gR volume (-R) R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have hc : Continuous (fun t => ((t - 2 * μ) ^ 2 - L ^ 2) * M) :=
      (((continuous_id.sub continuous_const).pow 2).sub continuous_const).mul continuous_const
    exact (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator measurableSet_Ioc
  have hpt : ∀ t, gR t ≤ gL t := by
    intro t
    dsimp only [gL, gR]
    by_cases ht : t ∈ Set.Ioc (2 * μ - L) (2 * μ + L)
    · simp only [Set.indicator_of_mem ht]
      have hsq : (t - 2 * μ) ^ 2 - L ^ 2 ≤ 0 := by
        have h1 : -L ≤ t - 2 * μ := by linarith [ht.1]
        have h2 : t - 2 * μ ≤ L := by linarith [ht.2]
        nlinarith
      have hlam := Lambda_le_maxOverlap_div hN A B t
      nlinarith
    · simp only [Set.indicator_of_notMem ht]
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      have hsq : 0 ≤ (t - 2 * μ) ^ 2 - L ^ 2 := by
        rcases ht with hle | hgt
        · nlinarith
        · nlinarith
      exact mul_nonneg hsq (Lambda_nonneg N A B t)
  have hineq : ∫ t in (-R)..R, gR t ≤ ∫ t in (-R)..R, gL t :=
    intervalIntegral.integral_mono_on (by linarith) hgR_int (hgL_cont.intervalIntegrable _ _)
      (fun t _ => hpt t)
  have hlhs_eval : ∫ t in (-R)..R, gL t = (2 / 3 - 2 * μ ^ 2) - L ^ 2 := by
    rw [integral_extend_of_support hgL_cont hR_ge2 (fun t ht => by
      dsimp only [gL]; rw [Lambda_eq_zero_of_abs_ge_two hN hunion ht, mul_zero])]
    have heq : gL = fun t => (t - 2 * μ) ^ 2 * Lambda N A B t - L ^ 2 * Lambda N A B t := by
      ext t; dsimp only [gL]; ring
    have hgc1 : Continuous (fun t => (t - 2 * μ) ^ 2 * Lambda N A B t) := by fun_prop
    have hgc2 : Continuous (fun t => L ^ 2 * Lambda N A B t) := by fun_prop
    rw [heq, intervalIntegral.integral_sub (hgc1.intervalIntegrable _ _) (hgc2.intervalIntegrable _
      _),
      intervalIntegral.integral_const_mul, hvar, integral_Lambda_eq_one hN hdisj hunion hcard]
    ring
  have hrhs_eval : ∫ t in (-R)..R, gR t = -(4 / 3 : ℝ) * M * L ^ 3 := by
    have hsub : Set.Ioc (2 * μ - L) (2 * μ + L) ⊆ Set.Ioc (-R) R := fun t ht =>
      ⟨lt_trans hR_lo ht.1, ht.2.trans hR_hi⟩
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub,
      ← intervalIntegral.integral_of_le (by linarith : 2 * μ - L ≤ 2 * μ + L)]
    have hd : ∀ t ∈ Set.uIcc (2 * μ - L) (2 * μ + L),
        HasDerivAt (fun t => ((t - 2 * μ) ^ 3 / 3 - L ^ 2 * (t - 2 * μ)) * M)
          (((t - 2 * μ) ^ 2 - L ^ 2) * M) t := by
      intro t _
      have h1 : HasDerivAt (fun t => t - 2 * μ) 1 t := (hasDerivAt_id' t).sub_const (2 * μ)
      have h2 := ((h1.fun_pow 3).div_const 3).fun_sub (h1.const_mul (L ^ 2))
      have h3 := h2.mul_const M
      have hval : (((3 : ℕ) : ℝ) * (t - 2 * μ) ^ (3 - 1) * 1 / 3 - L ^ 2 * 1) * M =
          ((t - 2 * μ) ^ 2 - L ^ 2) * M := by push_cast; ring
      rwa [hval] at h3
    have hc : Continuous (fun t => ((t - 2 * μ) ^ 2 - L ^ 2) * M) :=
      (((continuous_id.sub continuous_const).pow 2).sub continuous_const).mul continuous_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    ring
  have hcomb : 1 / (12 * M ^ 2) ≤ 2 / 3 - 2 * μ ^ 2 := by
    have h1 : L ^ 2 - 4 / 3 * M * L ^ 3 = 1 / (12 * M ^ 2) := by
      dsimp only [L]
      field_simp
      ring
    linarith
  have h12M2 : 0 < 12 * M ^ 2 := by positivity
  have hmul := (div_le_iff₀ h12M2).mp hcomb
  linarith

/-- Regime III lower bound: if $\mu_f \ge \frac{11}{50}$, then $\frac{\text{MaxOverlap}(A, B)}{N}
\ge \frac{38058}{100000}$. -/
theorem regime3_lower_bound {N : ℕ} (hN : 1 ≤ N) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (hcard : A.card = B.card) (hmu : (11 : ℝ) / 50 ≤ muF N A) :
    (38058 : ℝ) / 100000 ≤ (MaxOverlap A B : ℝ) / (N : ℝ) := by
  have hvar := moser_variance_ineq hN hdisj hunion hcard
  set M : ℝ := (MaxOverlap A B : ℝ) / (N : ℝ)
  have hM_nonneg : 0 ≤ M := by positivity
  have hmu2 : (11 / 50 : ℝ) ^ 2 ≤ (muF N A) ^ 2 := by nlinarith
  have hbound : 1 ≤ M ^ 2 * (8 - 24 * (11 / 50 : ℝ) ^ 2) := by nlinarith [sq_nonneg M]
  nlinarith

end Erdos36
