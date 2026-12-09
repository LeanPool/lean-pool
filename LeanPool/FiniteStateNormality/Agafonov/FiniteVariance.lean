/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.WeightedNormality

/-! Elementary variance and concentration identities for finite probability spaces. -/

@[expose] public section


namespace Agafonov
open scoped BigOperators

/-- Pairwise independent Bernoulli variables have the usual variance, including
at the boundary of the probability simplex. -/
theorem finite_weighted_bernoulli_variance {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (μ : Ω → ℝ) (X : ι → Ω → ℝ) (p : ℝ)
    (hmass : ∑ ω, μ ω = 1)
    (hX : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hmean : ∀ i, ∑ ω, μ ω * X i ω = p)
    (hpair : ∀ i j, i ≠ j → ∑ ω, μ ω * (X i ω * X j ω) = p ^ 2) :
    ∑ ω, μ ω * ((∑ i, X i ω) - (Fintype.card ι : ℝ) * p) ^ 2 =
      (Fintype.card ι : ℝ) * p * (1 - p) := by
  classical
  have hdiag (i : ι) : ∑ ω, μ ω * (X i ω * X i ω) = p := by
    convert hmean i using 1
    apply Finset.sum_congr rfl
    intro ω _
    rcases hX i ω with h | h <;> simp [h]
  have hcenter (i j : ι) :
      ∑ ω, μ ω * ((X i ω - p) * (X j ω - p)) =
        if i = j then p * (1 - p) else 0 := by
    have hexpand :
        ∑ ω, μ ω * ((X i ω - p) * (X j ω - p)) =
          (∑ ω, μ ω * (X i ω * X j ω)) -
            p * (∑ ω, μ ω * X i ω) - p * (∑ ω, μ ω * X j ω) +
            p ^ 2 * (∑ ω, μ ω) := by
      calc
        _ = ∑ ω, (μ ω * (X i ω * X j ω) - p * (μ ω * X i ω) -
            p * (μ ω * X j ω) + p ^ 2 * μ ω) := by
          apply Finset.sum_congr rfl
          intro ω _
          ring
        _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hexpand, hmean i, hmean j, hmass]
    by_cases hij : i = j
    · subst j
      rw [hdiag]
      simp only [ite_true]
      ring
    · rw [hpair i j hij]
      simp only [ite_eq_right hij]
      ring
  calc
    _ = ∑ ω, μ ω * (∑ i, (X i ω - p)) ^ 2 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ ω, ∑ i, ∑ j, μ ω * ((X i ω - p) * (X j ω - p)) := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [pow_two, Fintype.sum_mul_sum]
      simp only [Finset.mul_sum]
    _ = ∑ i, ∑ j, ∑ ω, μ ω * ((X i ω - p) * (X j ω - p)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ i : ι, ∑ j : ι, if i = j then p * (1 - p) else 0 := by
      simp only [hcenter]
    _ = _ := by simp [mul_assoc]

/-- Finite weighted Chebyshev inequality, with no normalization assumption. -/
theorem finite_weighted_chebyshev {Ω : Type*} [Fintype Ω]
    (μ Y : Ω → ℝ) (δ : ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hδ : 0 ≤ δ) :
    δ ^ 2 * (∑ ω ∈ Finset.univ.filter (fun ω => δ ≤ |Y ω|), μ ω) ≤
      ∑ ω, μ ω * (Y ω) ^ 2 := by
  classical
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => δ ≤ |Y ω|), μ ω * (Y ω) ^ 2 := by
      apply Finset.sum_le_sum
      intro ω hω
      have hbound : δ ^ 2 ≤ (Y ω) ^ 2 := by
        have habs : δ ≤ |Y ω| := (Finset.mem_filter.mp hω).2
        nlinarith [sq_abs (Y ω)]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hbound (hμ ω)
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro ω _ _
      exact mul_nonneg (hμ ω) (sq_nonneg _)

/-- The divided form of finite weighted Chebyshev. -/
theorem finite_weighted_chebyshev_div {Ω : Type*} [Fintype Ω]
    (μ Y : Ω → ℝ) (δ : ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hδ : 0 < δ) :
    (∑ ω ∈ Finset.univ.filter (fun ω => δ ≤ |Y ω|), μ ω) ≤
      (∑ ω, μ ω * (Y ω) ^ 2) / δ ^ 2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hδ)).2
  simpa [mul_comm] using finite_weighted_chebyshev μ Y δ hμ hδ.le

/-- The first absolute moment is bounded by the second moment on a finite
probability space. Zero-probability outcomes are allowed. -/
theorem finite_weighted_abs_sum_sq_le {Ω : Type*} [Fintype Ω]
    (μ Y : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hmass : ∑ ω, μ ω = 1) :
    (∑ ω, μ ω * |Y ω|) ^ 2 ≤ ∑ ω, μ ω * (Y ω) ^ 2 := by
  let m : ℝ := ∑ ω, μ ω * |Y ω|
  have hnonneg : 0 ≤ ∑ ω, μ ω * (|Y ω| - m) ^ 2 :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hμ ω) (sq_nonneg _)
  have hexpand : ∑ ω, μ ω * (|Y ω| - m) ^ 2 =
      (∑ ω, μ ω * (Y ω) ^ 2) - m ^ 2 := by
    calc
      _ = ∑ ω, (μ ω * (Y ω) ^ 2 - 2 * m * (μ ω * |Y ω|) + m ^ 2 * μ ω) := by
        apply Finset.sum_congr rfl
        intro ω _
        calc
          _ = μ ω * |Y ω| ^ 2 - 2 * m * (μ ω * |Y ω|) + m ^ 2 * μ ω := by ring
          _ = _ := by rw [sq_abs]
      _ = (∑ ω, μ ω * (Y ω) ^ 2) - 2 * m * (∑ ω, μ ω * |Y ω|) +
          m ^ 2 * (∑ ω, μ ω) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      _ = _ := by rw [hmass]; change _ - 2 * m * m + m ^ 2 * 1 = _; ring
  rw [hexpand] at hnonneg
  change m ^ 2 ≤ _
  linarith

/-- Finite weighted absolute deviation is bounded by root mean square. -/
theorem finite_weighted_abs_sum_le_sqrt {Ω : Type*} [Fintype Ω]
    (μ Y : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hmass : ∑ ω, μ ω = 1) :
    (∑ ω, μ ω * |Y ω|) ≤ Real.sqrt (∑ ω, μ ω * (Y ω) ^ 2) :=
  Real.le_sqrt_of_sq_le (finite_weighted_abs_sum_sq_le μ Y hμ hmass)

/-- A second-moment upper bound yields a first absolute moment upper bound. -/
theorem finite_weighted_abs_sum_le_sqrt_of_second_moment_le {Ω : Type*} [Fintype Ω]
    (μ Y : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hmass : ∑ ω, μ ω = 1)
    (V : ℝ) (hV : (∑ ω, μ ω * (Y ω) ^ 2) ≤ V) :
    (∑ ω, μ ω * |Y ω|) ≤ Real.sqrt V :=
  Real.le_sqrt_of_sq_le ((finite_weighted_abs_sum_sq_le μ Y hμ hmass).trans hV)

end Agafonov
