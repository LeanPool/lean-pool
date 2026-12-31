/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import LeanPool.SetsOfUniqueness.Pseudofunction
import Mathlib.Analysis.Convex.Integral
import Mathlib.Order.Filter.AtTopBot.Interval

/-!
# Square-summable coefficients (PROOF.md, 6.4 and 6.5)

If `∑ |T(n)|² < ∞` and the partial sums of `T` tend to `0` almost everywhere, then `T = 0` (6.4). If
`|⟨g, T⟩| ≤ C ∫ |g|` for all `g`, then `∑ |T(n)|² < ∞` (6.5). Removability (7.2) combines the two
with the key estimate. The file also has Parseval's formula for finite trigonometric sums. Integrals
over the circle are for the measure of total mass `2π`.
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set

/-- Integrals over the circle in terms of the normalized measure: the factor is `2π`. -/
theorem integral_eq_two_pi_mul_haar (f : 𝕋 → ℝ) :
    ∫ x : 𝕋, f x = 2 * Real.pi * ∫ x, f x ∂AddCircle.haarAddCircle := by
  rw [AddCircle.integral_haarAddCircle, smul_eq_mul, mul_inv_cancel_left₀ Real.two_pi_pos.ne']

/-- Parseval for finite trigonometric sums: `∫ |∑ c(n) exp (i n x)|² dx = 2π ∑ |c(n)|²`; the measure
of the circle is `2π`. -/
theorem integral_norm_sq_sum (s : Finset ℤ) (c : ℤ → ℂ) :
    ∫ x : 𝕋, ‖∑ n ∈ s, c n * AddCircle.fourier n x‖ ^ 2 = 2 * Real.pi * ∑ n ∈ s, ‖c n‖ ^ 2 := by
  set f : C(𝕋, ℂ) := ∑ n ∈ s, c n • AddCircle.fourier n with hf
  have hfx : ∀ x, ∑ n ∈ s, c n * AddCircle.fourier n x = f x := fun x => by
    simp [hf]
  have h1 : ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f =
      ∑ n ∈ s, c n • AddCircle.fourierLp 2 n := by
    simp only [hf, map_sum, map_smul]
  have h2 := ContinuousMap.inner_toLp (𝕜 := ℂ) (AddCircle.haarAddCircle (T := 2 * Real.pi)) f f
  rw [h1, AddCircle.orthonormal_fourier.inner_sum] at h2
  simp_rw [hfx]
  rw [integral_eq_two_pi_mul_haar]
  congr 1
  have h3 : ((∫ x, ‖f x‖ ^ 2 ∂AddCircle.haarAddCircle : ℝ) : ℂ) =
      ((∑ n ∈ s, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    push_cast
    simp_rw [← Complex.mul_conj', ← h2, mul_comm]
  exact_mod_cast h3

/-- Continuous functions on the circle are integrable. -/
theorem integrable_of_continuous_circle {f : 𝕋 → ℝ} (hf : Continuous f) (μ : Measure 𝕋)
    [IsFiniteMeasure μ] : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Fatou's lemma for continuous functions `F_K ≥ 0` on the circle whose integrals are at most `B`:
if they tend to a continuous `f ≥ 0` almost everywhere, then `∫ f ≤ B`. -/
theorem integral_le_of_ae_tendsto (F : ℕ → 𝕋 → ℝ) (f : 𝕋 → ℝ) (B : ℝ) (hF : ∀ K, Continuous (F K))
    (hF0 : ∀ K x, 0 ≤ F K x) (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) (hB : ∀ K, ∫ x : 𝕋, F K x ≤ B)
    (h : ∀ᵐ x : 𝕋, Tendsto (fun K => F K x) atTop (𝓝 (f x))) : ∫ x : 𝕋, f x ≤ B := by
  have hB0 : 0 ≤ B := (integral_nonneg (hF0 0)).trans (hB 0)
  rw [← ENNReal.ofReal_le_ofReal_iff hB0, ofReal_integral_eq_lintegral_ofReal
    (integrable_of_continuous_circle hf volume) (Eventually.of_forall hf0)]
  calc ∫⁻ x : 𝕋, ENNReal.ofReal (f x)
      = ∫⁻ x : 𝕋, liminf (fun K => ENNReal.ofReal (F K x)) atTop := by
        refine lintegral_congr_ae ?_
        filter_upwards [h] with x hx
        exact ((ENNReal.continuous_ofReal.tendsto _).comp hx).liminf_eq.symm
    _ ≤ liminf (fun K => ∫⁻ x : 𝕋, ENNReal.ofReal (F K x)) atTop :=
        lintegral_liminf_le fun K => ENNReal.measurable_ofReal.comp (hF K).measurable
    _ ≤ ENNReal.ofReal B := by
        refine liminf_le_of_frequently_le' (Frequently.of_forall fun K => ?_)
        rw [← ofReal_integral_eq_lintegral_ofReal
          (integrable_of_continuous_circle (hF K) volume) (Eventually.of_forall (hF0 K))]
        exact ENNReal.ofReal_le_ofReal (hB K)

/-- The difference of two partial sums is a sum over the frequencies in between. -/
theorem partialSum_sub_partialSum (c : ℤ → ℂ) {N K : ℕ} (hNK : N ≤ K) (x : 𝕋) :
    partialSum c K x - partialSum c N x =
      ∑ n ∈ Finset.Icc (-(K : ℤ)) K \ Finset.Icc (-(N : ℤ)) N, c n * AddCircle.fourier n x := by
  rw [partialSum_apply, partialSum_apply,
    ← Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc (by omega) (by omega))]

/-- The inequality `∑_{|n| ≤ N} |T n|² ≤ ∑_{|n| > N} |T n|²` of 6.4, in the form `2 σ_N ≤ σ_∞`. -/
theorem two_mul_sum_sq_le (T : PF) (hT : Summable fun n : ℤ => ‖T n‖ ^ 2)
    (h : ∀ᵐ x : 𝕋, Tendsto (fun N : ℕ => partialSum T N x) atTop (𝓝 0)) (N : ℕ) :
    2 * ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖T n‖ ^ 2 ≤ ∑' n : ℤ, ‖T n‖ ^ 2 := by
  have h1 : ∫ x : 𝕋, ‖partialSum T N x‖ ^ 2 ≤
      2 * Real.pi * (∑' n : ℤ, ‖T n‖ ^ 2 - ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖T n‖ ^ 2) := by
    refine integral_le_of_ae_tendsto (fun K x => ‖partialSum T (K + N) x - partialSum T N x‖ ^ 2)
      _ _ (fun K => ?_) (fun K x => by positivity) ?_ (fun x => by positivity) (fun K => ?_) ?_
    · exact ((continuous_partialSum _ _).sub (continuous_partialSum _ _)).norm.pow 2
    · exact (continuous_partialSum _ _).norm.pow 2
    · simp_rw [partialSum_sub_partialSum T (Nat.le_add_left N K)]
      rw [integral_norm_sq_sum,
        Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc (by omega) (by omega))]
      have := hT.sum_le_tsum (Finset.Icc (-((K + N : ℕ) : ℤ)) (K + N : ℕ)) fun n _ => by positivity
      gcongr
    · filter_upwards [h] with x hx
      have h2 := ((hx.comp (tendsto_add_atTop_nat N)).sub_const (partialSum T N x)).norm.pow 2
      simpa using h2
  simp_rw [partialSum_apply] at h1
  rw [integral_norm_sq_sum] at h1
  have h3 := le_of_mul_le_mul_left h1 Real.two_pi_pos
  linarith

/-- (6.4) `T = 0` if `∑ |T(n)|² < ∞` and the partial sums of `T` tend to `0` almost everywhere. -/
theorem eq_zero_of_summable_sq (T : PF) (hT : Summable fun n : ℤ => ‖T n‖ ^ 2)
    (h : ∀ᵐ x : 𝕋, Tendsto (fun N : ℕ => partialSum T N x) atTop (𝓝 0)) : T = 0 := by
  have h1 := (hT.hasSum.comp (Finset.tendsto_Icc_neg (R := ℤ))).const_mul 2
  have h2 : 2 * ∑' n : ℤ, ‖T n‖ ^ 2 ≤ ∑' n : ℤ, ‖T n‖ ^ 2 :=
    le_of_tendsto' h1 fun N => two_mul_sum_sq_le T hT h N
  refine PF_ext fun n => ?_
  have h3 : ‖T n‖ ^ 2 ≤ ∑' n : ℤ, ‖T n‖ ^ 2 := hT.le_tsum n fun _ _ => by positivity
  have h4 : ‖T n‖ ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
  simpa [PF_zero_apply] using h4

/-- Cauchy–Schwarz on the circle, whose measure is `2π`: `(∫ f)² ≤ 2π ∫ f²`. -/
theorem sq_integral_le_two_pi_mul {f : 𝕋 → ℝ} (hf : Continuous f) :
    (∫ x : 𝕋, f x) ^ 2 ≤ 2 * Real.pi * ∫ x : 𝕋, f x ^ 2 := by
  have h : (∫ x, f x ∂AddCircle.haarAddCircle) ^ 2 ≤ ∫ x, f x ^ 2 ∂AddCircle.haarAddCircle :=
    (even_two.convexOn_pow (𝕜 := ℝ)).map_integral_le (continuous_pow 2).continuousOn isClosed_univ
      (Eventually.of_forall fun _ => mem_univ _) (integrable_of_continuous_circle hf _)
      (integrable_of_continuous_circle (hf.pow 2) _)
  rw [integral_eq_two_pi_mul_haar, integral_eq_two_pi_mul_haar, mul_pow, sq (2 * Real.pi),
    mul_assoc]
  gcongr

/-- The test function `g = ∑_{n ∈ s} conj (T (-n)) exp (i n x)` of 6.5; it has
`⟨g, T⟩ = ∑_{n ∈ s} |T (-n)|²`. -/
theorem exists_conj_test_function (T : PF) (s : Finset ℤ) : ∃ g : Wiener,
    (∀ x, ev g x = ∑ n ∈ s, (starRingEnd ℂ) (T (-n)) * AddCircle.fourier n x) ∧
      pair g T = ((∑ n ∈ s, ‖T (-n)‖ ^ 2 : ℝ) : ℂ) := by
  classical
  let a : ℤ → ℂ := fun n => if n ∈ s then (starRingEnd ℂ) (T (-n)) else 0
  have ha : ∀ n ∈ s, a n = (starRingEnd ℂ) (T (-n)) := fun n hn => by simp [a, hn]
  have ha0 : ∀ n ∉ s, a n = 0 := fun n hn => by simp [a, hn]
  obtain ⟨g, -, hg, hgc⟩ := exists_wiener_of_series a id
    (summable_of_ne_finset_zero (s := s) fun n hn => by simp [ha0 n hn])
  have hcoeff : ∀ k, coeff g k = a k := fun k => by
    have h1 := hasSum_single (f := fun i => if id i = k then a i else 0) k
      (fun i hi => by simp [hi])
    simpa using (hgc k).unique h1
  refine ⟨g, fun x => ?_, ?_⟩
  · rw [(hg x).unique (hasSum_sum_of_ne_finset_zero (s := s) fun n hn => by simp [ha0 n hn])]
    exact Finset.sum_congr rfl fun n hn => by rw [ha n hn, id]
  · rw [pair_eq, tsum_eq_sum (s := s) fun n hn => by rw [hcoeff, ha0 n hn, zero_mul]]
    push_cast
    exact Finset.sum_congr rfl fun n hn => by rw [hcoeff, ha n hn, Complex.conj_mul']

/-- (6.5) An `L¹` bound for the functional gives square-summable coefficients: if
`|⟨g, T⟩| ≤ C ∫ |g|` for all `g` in the Wiener algebra, then `∑ |T(n)|² < ∞`. -/
theorem summable_sq_of_pair_le (T : PF) (C : ℝ)
    (h : ∀ g : Wiener, ‖pair g T‖ ≤ C * ∫ x : 𝕋, ‖ev g x‖) : Summable fun n : ℤ => ‖T n‖ ^ 2 := by
  have h1 : Summable fun n : ℤ => ‖T (-n)‖ ^ 2 := by
    refine summable_of_sum_le (c := (2 * Real.pi * C) ^ 2) (fun n => by positivity) fun s => ?_
    obtain ⟨g, hg, hgT⟩ := exists_conj_test_function T s
    set σ : ℝ := ∑ n ∈ s, ‖T (-n)‖ ^ 2 with hσ
    have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun n _ => by positivity
    have h2 : σ ≤ C * ∫ x : 𝕋, ‖ev g x‖ := by
      have := h g
      rwa [hgT, Complex.norm_real, Real.norm_of_nonneg hσ0] at this
    have h3 : (∫ x : 𝕋, ‖ev g x‖) ^ 2 ≤ 2 * Real.pi * (2 * Real.pi * σ) := by
      refine (sq_integral_le_two_pi_mul (continuous_ev g).norm).trans (le_of_eq ?_)
      simp_rw [hg]
      rw [integral_norm_sq_sum]
      simp [hσ]
    have h4 : σ ^ 2 ≤ (2 * Real.pi * C) ^ 2 * σ := by
      calc σ ^ 2 ≤ (C * ∫ x : 𝕋, ‖ev g x‖) ^ 2 := pow_le_pow_left₀ hσ0 h2 2
        _ = C ^ 2 * (∫ x : 𝕋, ‖ev g x‖) ^ 2 := by ring
        _ ≤ C ^ 2 * (2 * Real.pi * (2 * Real.pi * σ)) := by gcongr
        _ = (2 * Real.pi * C) ^ 2 * σ := by ring
    rcases hσ0.eq_or_lt with h5 | h5
    · rw [← h5]; positivity
    · exact le_of_mul_le_mul_right (by rwa [← sq]) h5
  exact (Equiv.neg ℤ).summable_iff.mp h1

end Uniq
