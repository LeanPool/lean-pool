/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import LeanPool.SetsOfUniqueness.SquareSummable
import Mathlib.Algebra.Order.Chebyshev

/-!
# Cantor–Lebesgue, and closed sets of positive measure (PROOF.md, 8.1 and 8.2)

If the partial sums of a trigonometric series tend to `0` almost everywhere, its coefficients tend
to `0`, so that the series is a pseudofunction (8.1). The Fourier coefficients of the indicator
function of a closed set of positive measure form a nonzero pseudofunction supported in the set
(8.2). Both are used in the proof of the Interior theorem (8.4).
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set

/-- A function on `ℤ` that tends to `0` is a pseudofunction. -/
theorem exists_PF_of_tendsto (c : ℤ → ℂ) (h : Tendsto c cofinite (𝓝 0)) :
    ∃ S : PF, ∀ n, S n = c n :=
  ⟨show ZeroAtInftyContinuousMap ℤ ℂ from
    { toFun := c
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by rwa [cocompact_eq_cofinite] }, fun _ => rfl⟩

/-- If `d ≥ 0` and `(d / (1 + d))² → 0`, then `d → 0`. -/
theorem tendsto_zero_of_sq_div_one_add {d : ℕ → ℝ} (hd : ∀ n, 0 ≤ d n)
    (h : Tendsto (fun n => (d n / (1 + d n)) ^ 2) atTop (𝓝 0)) : Tendsto d atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => d n / (1 + d n)) atTop (𝓝 0) := by
    have h2 := h.sqrt
    rw [Real.sqrt_zero] at h2
    refine h2.congr fun n => Real.sqrt_sq ?_
    have := hd n
    positivity
  have h3 := h1.div (tendsto_const_nhds.sub h1) (by norm_num : (1 : ℝ) - 0 ≠ 0)
  rw [zero_div] at h3
  refine h3.congr fun n => ?_
  have h4 : 1 + d n ≠ 0 := by have := hd n; positivity
  have h5 : 1 - d n / (1 + d n) = (1 + d n)⁻¹ := by field_simp; ring
  rw [Pi.div_apply, h5, div_inv_eq_mul, div_mul_cancel₀ _ h4]

/-- Cantor–Lebesgue for blocks `S n` of at most `M` frequencies: if the sums over the blocks tend to
`0` almost everywhere, the sums of the absolute values of their coefficients tend to `0`. -/
theorem tendsto_sum_norm_of_ae_tendsto (c : ℤ → ℂ) (S : ℕ → Finset ℤ) (M : ℕ)
    (hS : ∀ n, (S n).card ≤ M)
    (h : ∀ᵐ x : 𝕋, Tendsto (fun n => ∑ m ∈ S n, c m * AddCircle.fourier m x) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ m ∈ S n, ‖c m‖) atTop (𝓝 0) := by
  set d : ℕ → ℝ := fun n => ∑ m ∈ S n, ‖c m‖ with hd
  have hd0 : ∀ n, 0 ≤ d n := fun n => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hd1 : ∀ n, 0 < 1 + d n := fun n => by have := hd0 n; positivity
  have hle : ∀ (n : ℕ) (x : 𝕋), ‖∑ m ∈ S n, c m * AddCircle.fourier m x‖ ≤ d n := fun n x =>
    norm_sum_le_of_le _ fun m _ => by
      rw [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, mul_one]
  have h1 : Tendsto (fun n => ∫ x : 𝕋, (‖∑ m ∈ S n, c m * AddCircle.fourier m x‖ / (1 + d n)) ^ 2)
      atTop (𝓝 (∫ _ : 𝕋, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (integrable_const _)
      (fun n => Eventually.of_forall fun x => ?_) ?_
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · rw [Real.norm_of_nonneg (by positivity)]
      refine pow_le_one₀ (div_nonneg (norm_nonneg _) (hd1 n).le) ((div_le_one (hd1 n)).mpr ?_)
      exact (hle n x).trans (by linarith)
    · filter_upwards [h] with x hx
      have h2 := hx.norm.pow 2
      rw [norm_zero, zero_pow two_ne_zero] at h2
      refine squeeze_zero (fun n => by positivity) (fun n => ?_) h2
      exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (hd1 n).le)
        (div_le_self (norm_nonneg _) (by linarith [hd0 n])) 2
  rw [integral_zero] at h1
  have h3 : ∀ n, (d n / (1 + d n)) ^ 2 ≤ M / (2 * Real.pi) *
      ∫ x : 𝕋, (‖∑ m ∈ S n, c m * AddCircle.fourier m x‖ / (1 + d n)) ^ 2 := fun n => by
    have h4 : d n ^ 2 ≤ M * ∑ m ∈ S n, ‖c m‖ ^ 2 :=
      (sq_sum_le_card_mul_sum_sq (s := S n) (f := fun m => ‖c m‖)).trans
        (by gcongr; exact_mod_cast hS n)
    have h5 := hd1 n
    simp_rw [div_pow]
    rw [integral_div, integral_norm_sq_sum]
    calc d n ^ 2 / (1 + d n) ^ 2 ≤ (M * ∑ m ∈ S n, ‖c m‖ ^ 2) / (1 + d n) ^ 2 := by gcongr
      _ = _ := by field_simp
  refine tendsto_zero_of_sq_div_one_add hd0 (squeeze_zero (fun n => by positivity) h3 ?_)
  simpa using h1.const_mul (M / (2 * Real.pi))

/-- (8.1) Cantor–Lebesgue, for convergence almost everywhere on the circle: if the partial sums of a
series tend to `0` almost everywhere, its coefficients are those of a pseudofunction. -/
theorem cantor_lebesgue (c : ℤ → ℂ)
    (h : ∀ᵐ x : 𝕋, Tendsto (fun N : ℕ => partialSum c N x) atTop (𝓝 0)) :
    ∃ S : PF, ∀ n, S n = c n := by
  have h1 := tendsto_sum_norm_of_ae_tendsto c
    (fun n => Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ) \ Finset.Icc (-(n : ℤ)) n) 2
    (fun n => by
      rw [Finset.card_sdiff_of_subset (Finset.Icc_subset_Icc (by omega) (by omega)), Int.card_Icc,
        Int.card_Icc]
      omega)
    (by
      filter_upwards [h] with x hx
      have h2 := (hx.comp (tendsto_add_atTop_nat 1)).sub hx
      rw [sub_zero] at h2
      exact h2.congr fun n => partialSum_sub_partialSum c (Nat.le_succ n) x)
  refine exists_PF_of_tendsto c (Metric.tendsto_nhds.mpr fun ε hε => ?_)
  obtain ⟨N, hN⟩ := (h1.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  rw [eventually_cofinite]
  refine (Set.finite_Icc (-(N : ℤ)) N).subset fun m hm => ?_
  by_contra hmN
  rw [Set.mem_Icc] at hmN
  refine hm ?_
  rw [dist_zero_right]
  refine lt_of_le_of_lt ?_ (hN (m.natAbs - 1) (by omega))
  refine Finset.single_le_sum (f := fun m => ‖c m‖) (fun _ _ => norm_nonneg _) ?_
  rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc]
  omega

/-- The Fourier coefficients of an indicator function are integrals of characters over the set. -/
theorem fourierCoeff_indicator_neg {E : Set 𝕋} (hE : MeasurableSet E) (k : ℤ) :
    AddCircle.fourierCoeff (E.indicator fun _ => (1 : ℂ)) (-k) =
      ∫ x in E, AddCircle.fourier k x ∂AddCircle.haarAddCircle := by
  rw [AddCircle.fourierCoeff, neg_neg, ← integral_indicator hE]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ E <;> simp [hx]

/-- The Fourier coefficients of an indicator function tend to `0`. -/
theorem tendsto_fourierCoeff_indicator {E : Set 𝕋} (hE : MeasurableSet E) :
    Tendsto (AddCircle.fourierCoeff (E.indicator fun _ => (1 : ℂ))) cofinite (𝓝 0) := by
  have hL : MemLp (E.indicator fun _ => (1 : ℂ)) 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
    memLp_indicator_const 2 hE.nullMeasurableSet 1 (Or.inr (measure_ne_top _ _))
  have h1 := (AddCircle.hasSum_sq_fourierCoeff (hL.toLp _)).summable.tendsto_cofinite_zero.sqrt
  rw [AddCircle.fourierCoeff_congr_ae hL.coeFn_toLp] at h1
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h1
  exact tendsto_zero_iff_norm_tendsto_zero.mpr h1

/-- The Fourier series of an element of the Wiener algebra can be integrated termwise over a set. -/
theorem tsum_coeff_mul_setIntegral (f : Wiener) (E : Set 𝕋) :
    ∑' k : ℤ, coeff f k * ∫ x in E, AddCircle.fourier k x ∂AddCircle.haarAddCircle =
      ∫ x in E, ev f x ∂AddCircle.haarAddCircle := by
  have hn : ∀ (k : ℤ) (x : 𝕋), ‖coeff f k * AddCircle.fourier k x‖ = ‖coeff f k‖ := fun k x => by
    rw [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, mul_one]
  have hsum : Summable fun k : ℤ =>
      ∫ x in E, ‖coeff f k * AddCircle.fourier k x‖ ∂AddCircle.haarAddCircle := by
    simp_rw [hn, integral_const]
    exact (summable_norm_coeff f).const_smul _
  have hint : ∀ k : ℤ, Integrable (fun x : 𝕋 => coeff f k * AddCircle.fourier k x)
      (AddCircle.haarAddCircle.restrict E) := fun k =>
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  simp_rw [← integral_const_mul]
  rw [integral_tsum_of_summable_integral_norm hint hsum]
  simp_rw [(hasSum_ev f _).tsum_eq]

/-- (8.2) A closed set of positive measure carries a nonzero pseudofunction. -/
theorem exists_suppIn_of_measure_pos (E : Set 𝕋) (hE : IsClosed E) (h : 0 < volume E) :
    ∃ T : PF, T ≠ 0 ∧ SuppIn T E := by
  obtain ⟨T, hT⟩ := exists_PF_of_tendsto _ (tendsto_fourierCoeff_indicator hE.measurableSet)
  have hT' : ∀ k, T (-k) = ∫ x in E, AddCircle.fourier k x ∂AddCircle.haarAddCircle := fun k => by
    rw [hT, fourierCoeff_indicator_neg hE.measurableSet]
  refine ⟨T, fun h0 => ?_, fun f hf => ?_⟩
  · have h1 := hT' 0
    rw [h0, PF_zero_apply] at h1
    simp only [AddCircle.fourier_zero, integral_const, measureReal_restrict_apply_univ] at h1
    have h2 : AddCircle.haarAddCircle.real E = 0 := by simpa using h1.symm
    rw [measureReal_eq_zero_iff] at h2
    refine h.ne' ?_
    rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, h2, smul_zero]
  · rw [pair_eq]
    simp_rw [hT']
    rw [tsum_coeff_mul_setIntegral]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => hf.self_of_nhdsSet x hx

end Uniq
