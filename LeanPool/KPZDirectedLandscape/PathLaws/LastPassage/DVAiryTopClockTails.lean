/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryHermiteRayBernoulli
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryActualClockCountLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryRayCoefficientLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryIntegratedDiagonal
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryContourPositiveDecay

/-! # DV airy top clock tails -/

@[expose] public section

open Filter MeasureTheory Set
open ProbabilityTheory
open scoped BigOperators Topology NNReal

namespace PathLaws.DL

/-- Armstrong's positive contour estimate supplies the saddle bound used in
the positive-diagonal integration for the upper tail. DV Lemma 5.1(iii)
states the tail assertion used at the two long-time applications in Lemma 6.1. -/
theorem physical_airy_positive_saddle_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
      |physicalAiryProfile x| ≤ C * Real.exp (-(2 / 3 : ℝ) * x ^ (3 / 2 : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := PathLaws.airyContour_positive_saddle_bound
  refine ⟨C, hC, ?_⟩
  intro x hx
  simpa only [physicalAiryProfile] using (hbound x hx).2

/-- The Bernoulli factors from `brownian_melon_normalized_ray_count_law`
are bounded by the exponential of minus their sum. This is the finite product
step in the auxiliary lower top-clock bound with exponent 3/2. The cubic
bound in Dauvergne–Virág Lemma 5.1(iii) is the tail assertion cited in their
long-increment proof (lines 1722–1725 and 1740–1752). -/
theorem bernoulli_no_points_prod_le_exp {n : ℕ} (p : Fin n → Set.Icc (0 : ℝ) 1) :
    (∏ i, (1 - (p i : ℝ))) ≤ Real.exp (-(∑ i, (p i : ℝ))) := by
  classical
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro i _
    exact sub_nonneg.mpr (p i).2.2
  · intro i _
    simpa only [neg_add_eq_sub] using Real.add_one_le_exp (-(p i : ℝ))

/-- The actual-clock finite count has the same predicates as the normalized
ray count. This is the affine change of threshold used in
`brownianMelonLaw_ray_count_moments_scaled`. -/
theorem finite_actual_clock_count_eq_normalized_ray_count (s u : ℝ) (n : ℕ)
    (hn : 0 < n)
    (ht : 0 < Real.toNNReal (1 + 2 * s * (n : ℝ) ^ (-(1 / 3 : ℝ)))) :
    let t : ℕ → ℝ≥0 := fun _ => Real.toNNReal
      (1 + 2 * s * (n : ℝ) ^ (-(1 / 3 : ℝ)))
    let center := 2 * Real.sqrt n + 2 * s * (n : ℝ) ^ (1 / 6 : ℝ)
    let scale := Real.sqrt ((n : ℝ) ^ (-(1 / 3 : ℝ)))
    let b := (center + scale * (u - s ^ 2)) / Real.sqrt (t 0 : ℝ)
    (fun w => finiteClockCount s (r := 1) (fun _ => u) n w 0) = fun w =>
      (Finset.univ.filter (fun i : Fin n =>
        b < w i (t 0) / Real.sqrt (t 0 : ℝ))).card := by
  classical
  dsimp only
  funext w
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hscale : 0 < Real.sqrt ((n : ℝ) ^ (-(1 / 3 : ℝ))) := by
    apply Real.sqrt_pos.mpr
    positivity
  have hcast : ((Real.toNNReal
      (1 + 2 * s * (n : ℝ) ^ (-(1 / 3 : ℝ))) : ℝ≥0) : ℝ) =
        1 + 2 * s * (n : ℝ) ^ (-(1 / 3 : ℝ)) :=
    Real.coe_toNNReal _ (le_of_lt (Real.toNNReal_pos.mp ht))
  have hd : 0 < Real.sqrt (1 + 2 * s * (n : ℝ) ^ (-(1 / 3 : ℝ))) :=
    Real.sqrt_pos.mpr (Real.toNNReal_pos.mp ht)
  rw [hcast]
  constructor <;> intro h
  · rw [div_lt_div_iff_of_pos_right hd]
    rw [lt_div_iff₀ hscale] at h
    have hmul : (u - s ^ 2) * Real.sqrt ((n : ℝ) ^ (-(1 / 3 : ℝ))) =
        Real.sqrt ((n : ℝ) ^ (-(1 / 3 : ℝ))) * (u - s ^ 2) := mul_comm _ _
    linarith
  · rw [div_lt_div_iff_of_pos_right hd] at h
    rw [lt_div_iff₀ hscale]
    have hmul : (u - s ^ 2) * Real.sqrt ((n : ℝ) ^ (-(1 / 3 : ℝ))) =
        Real.sqrt ((n : ℝ) ^ (-(1 / 3 : ℝ))) * (u - s ^ 2) := mul_comm _ _
    linarith

/-- The finite actual-clock count has the Bernoulli-sum law of
`brownian_melon_normalized_ray_count_law`, after the affine threshold change. -/
theorem finite_actual_clock_bernoulli_law (s u : ℝ) (n : ℕ) (hn : 0 < n)
    (ht : 0 < Real.toNNReal (1 + 2 * s * (n : ℝ) ^ (-(1 / 3 : ℝ)))) :
    ∃ p : Fin n → Set.Icc (0 : ℝ) 1,
      Measure.map (fun w => finiteClockCount s (r := 1) (fun _ => u) n w 0)
        (brownianMelonLaw n : Measure (Fin n → NonnegativePath)) =
      Measure.map (fun x : Fin n → ℕ => ∑ i, x i)
        (Measure.pi fun i => ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 (p i)) := by
  let t : ℕ → ℝ≥0 := fun _ => Real.toNNReal
    (1 + 2 * s * (n : ℝ) ^ (-(1 / 3 : ℝ)))
  let b := (2 * Real.sqrt n + 2 * s * (n : ℝ) ^ (1 / 6 : ℝ) +
    Real.sqrt ((n : ℝ) ^ (-(1 / 3 : ℝ))) * (u - s ^ 2)) / Real.sqrt (t 0 : ℝ)
  obtain ⟨p, _, _, hp⟩ := PathLaws.brownian_melon_normalized_ray_count_law n t ht b
  refine ⟨p, ?_⟩
  rw [finite_actual_clock_count_eq_normalized_ray_count s u n hn ht]
  exact hp

private theorem measurable_actual_count (s u : ℝ) (n : ℕ) :
    Measurable (fun w => finiteClockCount s (r := 1) (fun _ => u) n w 0) := by
  exact measurable_pi_apply (0 : Fin (1 * 1)) |>.comp
    (measurable_finiteClockCount s (r := 1) (fun _ => u) n)

/-- Under the count law in `finite_actual_clock_bernoulli_law`, the finite
count's first moment is the sum of the Bernoulli parameters. -/
theorem finite_actual_clock_bernoulli_mean (s u : ℝ) (n : ℕ)
    (p : Fin n → Set.Icc (0 : ℝ) 1)
    (hlaw : Measure.map (fun w => finiteClockCount s (r := 1) (fun _ => u) n w 0)
        (brownianMelonLaw n : Measure (Fin n → NonnegativePath)) =
      Measure.map (fun x : Fin n → ℕ => ∑ i, x i)
        (Measure.pi fun i => bernoulliMeasure (1 : ℕ) 0 (p i))) :
    (∫ w, (finiteClockCount s (r := 1) (fun _ => u) n w 0 : ℝ)
      ∂(brownianMelonLaw n : Measure _)) = ∑ i, (p i : ℝ) := by
  let ν (i : Fin n) := bernoulliMeasure (1 : ℕ) 0 (p i)
  let D (x : Fin n → ℕ) := ∑ i, x i
  have hD : Measurable D := Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have htransfer :
      (∫ w, (finiteClockCount s (r := 1) (fun _ => u) n w 0 : ℝ)
        ∂(brownianMelonLaw n : Measure _)) = ∫ x, (D x : ℝ) ∂Measure.pi ν :=
    (integral_map (measurable_actual_count s u n).aemeasurable
      (measurable_of_countable (fun k : ℕ => (k : ℝ))).aestronglyMeasurable).symm.trans
      (hlaw ▸ integral_map hD.aemeasurable
        (measurable_of_countable (fun k : ℕ => (k : ℝ))).aestronglyMeasurable)
  rw [htransfer]
  simpa only [D, Nat.cast_sum] using (PathLaws.bernoulli_pi_mean_variance p).2.1

/-- The finite actual-clock zero atom is bounded by the exponential of
minus its first count moment, using `finite_actual_clock_bernoulli_law`. -/
theorem finite_actual_clock_zero_le_exp (s u : ℝ) (n : ℕ) (hn : 0 < n)
    (ht : 0 < Real.toNNReal (1 + 2 * s * (n : ℝ) ^ (-(1 / 3 : ℝ)))) :
    (brownianMelonLaw n : Measure (Fin n → NonnegativePath)).real
      {w | finiteClockCount s (r := 1) (fun _ => u) n w 0 = 0} ≤
      Real.exp (-(∫ w, (finiteClockCount s (r := 1) (fun _ => u) n w 0 : ℝ)
        ∂(brownianMelonLaw n : Measure _))) := by
  classical
  obtain ⟨p, hp⟩ := finite_actual_clock_bernoulli_law s u n hn ht
  let ν (i : Fin n) := bernoulliMeasure (1 : ℕ) 0 (p i)
  let D (x : Fin n → ℕ) := ∑ i, x i
  have hD : Measurable D := Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have htransfer :
      (∫ w, (0 : ℝ) ^ finiteClockCount s (r := 1) (fun _ => u) n w 0
        ∂(brownianMelonLaw n : Measure _)) = ∫ x, (0 : ℝ) ^ D x ∂Measure.pi ν :=
    (integral_map (measurable_actual_count s u n).aemeasurable
      (measurable_of_countable (fun k : ℕ => (0 : ℝ) ^ k)).aestronglyMeasurable).symm.trans
      (hp ▸ integral_map hD.aemeasurable
        (measurable_of_countable (fun k : ℕ => (0 : ℝ) ^ k)).aestronglyMeasurable)
  have hzero : (fun w => (0 : ℝ) ^ finiteClockCount s (r := 1) (fun _ => u) n w 0) =
      {w | finiteClockCount s (r := 1) (fun _ => u) n w 0 = 0}.indicator 1 := by
    funext w
    by_cases h : finiteClockCount s (r := 1) (fun _ => u) n w 0 = 0 <;> simp [h]
  have hprod : (∫ x, (0 : ℝ) ^ D x ∂Measure.pi ν) = ∏ i, (1 - (p i : ℝ)) := by
    have h := (PathLaws.bernoulli_pi_pgf p 0).2
    simpa only [ν, D, ← Finset.prod_pow_eq_pow_sum] using h.trans (by
      congr 1
      funext i
      ring)
  have hzset : MeasurableSet {w | finiteClockCount s (r := 1) (fun _ => u) n w 0 = 0} := by
    exact (measurable_actual_count s u n) (measurableSet_singleton 0)
  rw [hzero, integral_indicator_one hzset, hprod] at htransfer
  rw [htransfer]
  have hfiniteMean := finite_actual_clock_bernoulli_mean s u n p hp
  rw [hfiniteMean]
  exact bernoulli_no_points_prod_le_exp p

/-- The first finite actual-clock count moment converges to the diagonal
Airy integral, by `tendsto_brownian_edge_ray_factorial_moments` at order one. -/
theorem finite_actual_clock_first_moment_limit (s a : ℝ) :
    IntegrableOn (fun x => physicalAirySpectralKernel 0 x x) (Ici a) ∧
    (∀ᶠ n in atTop, Integrable (fun w =>
      (finiteClockCount s (r := 1) (fun _ => a) n w 0 : ℝ))
      (brownianMelonLaw n : Measure _)) ∧
    Tendsto (fun n => ∫ w, (finiteClockCount s (r := 1) (fun _ => a) n w 0 : ℝ)
      ∂(brownianMelonLaw n : Measure _)) atTop
      (𝓝 (∫ x in Ici a, physicalAirySpectralKernel 0 x x)) := by
  have h := (tendsto_brownian_edge_ray_factorial_moments s (-a)).2
  refine ⟨?_, ?_, ?_⟩
  · simpa only [neg_neg] using h.1
  · filter_upwards [h.2.2.1] with n hn
    simpa only [finiteClockCount, neg_neg] using hn.1
  · simpa only [finiteClockCount, neg_neg] using h.2.2.2.1

/-- The zero-count atom of the detrended ranked law is bounded by the
exponential of minus the Airy diagonal integral. The atom converges by
`detrended_ordered_clock_count_pgf` and the mean by
`tendsto_brownian_edge_ray_factorial_moments`. -/
theorem detrended_clock_zero_count_le_exp (s a : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (b : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2) - s ^ 2)))) :
    (P : Measure (ℕ → ℝ)).real {v | (fun _ : Fin (1 * 1) => {i | a < v i}.ncard) = 0} ≤
      Real.exp (-(∫ x in Ici a, physicalAirySpectralKernel 0 x x)) := by
  have hz := (detrended_ordered_clock_count_pgf s P hP (r := 1) (fun _ => a)).2.2.1 0
  have hm := (finite_actual_clock_first_moment_limit s a).2.2
  have hhlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have htlim : Tendsto (fun n : ℕ => 1 + 2 * s * (n : ℝ) ^ (-(1 / 3 : ℝ)))
      atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hhlim.const_mul (2 * s))
  have ht := htlim.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hbound : ∀ᶠ n in atTop,
      (brownianMelonLaw n : Measure (Fin n → NonnegativePath)).real
        {w | finiteClockCount s (r := 1) (fun _ => a) n w = 0} ≤
      Real.exp (-(∫ w, (finiteClockCount s (r := 1) (fun _ => a) n w 0 : ℝ)
        ∂(brownianMelonLaw n : Measure _))) := by
    filter_upwards [ht, eventually_gt_atTop 0] with n ht hn
    have h := finite_actual_clock_zero_le_exp s a n hn (Real.toNNReal_pos.mpr ht)
    have heq : {w | finiteClockCount s (r := 1) (fun _ => a) n w = 0} =
        {w | finiteClockCount s (r := 1) (fun _ => a) n w 0 = 0} := by
      ext w
      simp only [mem_ofPred_eq, funext_iff, Pi.zero_apply]
      constructor
      · intro h
        exact h 0
      · intro h i
        have : i = 0 := by apply Fin.ext; have := i.isLt; omega
        simpa only [this] using h
    simpa only [heq] using h
  exact le_of_tendsto_of_tendsto hz (Real.continuous_exp.continuousAt.tendsto.comp hm.neg) hbound

private theorem top_event_ae_zero_count (a : ℝ) (P : ProbabilityMeasure (ℕ → ℝ))
    (hord : ∀ᵐ v ∂(P : Measure (ℕ → ℝ)), StrictAnti v)
    (hfinite : ∀ᵐ v ∂(P : Measure (ℕ → ℝ)), {i | a < v i}.Finite) :
    {v | v 0 ≤ a} =ᵐ[(P : Measure (ℕ → ℝ))]
      {v | (fun _ : Fin (1 * 1) => {i | a < v i}.ncard) = 0} := by
  filter_upwards [hord, hfinite] with v hv hf
  simp only [funext_iff, Pi.zero_apply]
  apply propext
  constructor
  · intro h i
    rw [Set.ncard_eq_zero hf]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have hj' : v j ≤ v 0 := hv.antitone (Nat.zero_le j)
    exact (not_lt_of_ge (hj'.trans h)) hj
  · intro h
    have hz := h 0
    rw [Set.ncard_eq_zero hf] at hz
    have : 0 ∉ {i | a < v i} := by rw [hz]; simp
    exact le_of_not_gt this

/-- The no-points estimate for the top rank, using the strict ordering and
finite upper rays of `detrended_clock_subseq_finite_upper_rays`. -/
theorem detrended_clock_top_le_exp (s a : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (b : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2) - s ^ 2)))) :
    (P : Measure (ℕ → ℝ)).real {v | v 0 ≤ a} ≤
      Real.exp (-(∫ x in Ici a, physicalAirySpectralKernel 0 x x)) := by
  obtain ⟨Q, φ, hφ, hQ⟩ := exists_detrended_clock_subseq s
  have hPQ : P = Q := detrended_clock_readout_unique s P Q hP
    (fun _ _ rank hN => detrended_clock_subseq_readout s Q φ hφ hQ rank hN)
  have hord : ∀ᵐ v ∂(P : Measure (ℕ → ℝ)), StrictAnti v := by
    rw [hPQ]
    exact detrended_clock_subseq_strictAnti s Q φ hφ hQ
  have hfinite : ∀ᵐ v ∂(P : Measure (ℕ → ℝ)), {i | a < v i}.Finite := by
    rw [hPQ]
    exact (detrended_clock_subseq_finite_upper_rays s Q φ hφ hQ).mono (fun _ h => h a)
  have heq : {v | v 0 ≤ a} =ᵐ[(P : Measure (ℕ → ℝ))]
      {v | (fun _ : Fin (1 * 1) => {i | a < v i}.ncard) = 0} := by
    exact top_event_ae_zero_count a P hord hfinite
  rw [measureReal_def, measure_congr heq, ← measureReal_def]
  exact detrended_clock_zero_count_le_exp s a P hP

/-- The integrated diagonal estimate bounds the lower tail of the top rank
at the Airy count scale, by `physical_airy_integral_diagonal_error`. -/
theorem detrended_clock_top_lower_count_scale :
    ∃ C : ℝ, 0 < C ∧ ∀ (s x : ℝ) (P : ProbabilityMeasure (ℕ → ℝ)),
      (∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
        Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
          (𝓝 (P.map (fun z (b : Fin (1 * r)) =>
            z (rank (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2) - s ^ 2)))) →
      (P : Measure (ℕ → ℝ)).real {v | v 0 ≤ -x} ≤
        Real.exp (C - (max x 0 / (3 * Real.pi / 2) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2)) := by
  obtain ⟨C, hC, hdiag⟩ := physical_airy_integral_diagonal_error
  refine ⟨C, hC, ?_⟩
  intro s x P hP
  have h := (abs_le.mp (hdiag x).2).1
  refine (detrended_clock_top_le_exp s (-x) P hP).trans ?_
  apply Real.exp_le_exp.mpr
  linarith

/-- DV Lemma 5.1(iii) states a cubic lower top-clock tail, used in both
long-time applications of Lemma 6.1. This auxiliary lower estimate has exponent
3/2 and follows from the finite Bernoulli product and integrated-diagonal mean. -/
theorem detrended_clock_top_lower_tail :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ (s x : ℝ) (P : ProbabilityMeasure (ℕ → ℝ)),
      0 ≤ x →
      (∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
        Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
          (𝓝 (P.map (fun z (b : Fin (1 * r)) =>
            z (rank (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2) - s ^ 2)))) →
      (P : Measure (ℕ → ℝ)).real {v | v 0 ≤ -x} ≤
        C * Real.exp (-d * x ^ ((3 : ℝ) / 2)) := by
  obtain ⟨A, hA, hbound⟩ := detrended_clock_top_lower_count_scale
  -- Rewrite the positive physical count scale as a fixed decay coefficient.
  let κ : ℝ := (3 * Real.pi / 2) ^ ((2 : ℝ) / 3)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  refine ⟨Real.exp A, κ ^ (-(3 / 2 : ℝ)), Real.exp_pos _, ?_, ?_⟩
  · exact Real.rpow_pos_of_pos hκ _
  · intro s x P hx hP
    have h := hbound s x P hP
    rw [max_eq_left hx] at h
    have heq : (x / κ) ^ ((3 : ℝ) / 2) =
        κ ^ (-(3 / 2 : ℝ)) * x ^ ((3 : ℝ) / 2) := by
      rw [Real.div_rpow hx hκ.le, Real.rpow_neg hκ.le]
      ring
    change _ ≤ Real.exp (A - (x / κ) ^ ((3 : ℝ) / 2)) at h
    rw [heq, sub_eq_add_neg, Real.exp_add] at h
    simpa only [neg_mul] using h

/-- The finite count, its zero-atom limit, and its first-moment limit give this
comparison for the upper top-clock event. DV Lemma 5.1(iii) states the tail
assertion used in both long-time applications of Lemma 6.1. -/
theorem detrended_clock_top_gt_le_first_moment (s a : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (b : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2) - s ^ 2)))) :
    (P : Measure (ℕ → ℝ)).real {v | a < v 0} ≤
      ∫ x in Ici a, physicalAirySpectralKernel 0 x x := by
  classical
  obtain ⟨Q, φ, hφ, hQ⟩ := exists_detrended_clock_subseq s
  have hPQ : P = Q := detrended_clock_readout_unique s P Q hP
    (fun _ _ rank hN => detrended_clock_subseq_readout s Q φ hφ hQ rank hN)
  have hord : ∀ᵐ v ∂(P : Measure (ℕ → ℝ)), StrictAnti v := by
    rw [hPQ]
    exact detrended_clock_subseq_strictAnti s Q φ hφ hQ
  have hfinite : ∀ᵐ v ∂(P : Measure (ℕ → ℝ)), {i | a < v i}.Finite := by
    rw [hPQ]
    exact (detrended_clock_subseq_finite_upper_rays s Q φ hφ hQ).mono (fun _ h => h a)
  -- Finite upper rays and ordering identify the zero atom with the top event.
  have heq : {v | v 0 ≤ a} =ᵐ[(P : Measure (ℕ → ℝ))]
      {v | (fun _ : Fin (1 * 1) => {i | a < v i}.ncard) = 0} := by
    exact top_event_ae_zero_count a P hord hfinite
  have hz := (detrended_ordered_clock_count_pgf s P hP (r := 1) (fun _ => a)).2.2.1 0
  have hz' : Tendsto (fun n : ℕ =>
      (brownianMelonLaw n : Measure (Fin n → NonnegativePath)).real
        {w | finiteClockCount s (r := 1) (fun _ => a) n w = 0}) atTop
      (𝓝 ((P : Measure (ℕ → ℝ)).real {v | v 0 ≤ a})) := by
    rw [measureReal_def, measure_congr heq, ← measureReal_def]
    exact hz
  have hm := (finite_actual_clock_first_moment_limit s a).2
  -- Markov's inequality bounds the event that the real-valued count reaches one.
  have hle : ∀ᶠ n in atTop,
      1 - (brownianMelonLaw n : Measure (Fin n → NonnegativePath)).real
        {w | finiteClockCount s (r := 1) (fun _ => a) n w = 0} ≤
      ∫ w, (finiteClockCount s (r := 1) (fun _ => a) n w 0 : ℝ)
        ∂(brownianMelonLaw n : Measure _) := by
    filter_upwards [hm.1] with n hn
    let count := fun w : Fin n → NonnegativePath =>
      finiteClockCount s (r := 1) (fun _ => a) n w 0
    have hnonneg : 0 ≤ᵐ[(brownianMelonLaw n : Measure _)] fun w => (count w : ℝ) :=
      Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hnonneg hn (1 : ℝ)
    have hset : {w | (1 : ℝ) ≤ (count w : ℝ)} = {w | count w ≠ 0} := by
      ext w
      constructor
      · intro h
        exact (Nat.one_le_iff_ne_zero).mp (by exact_mod_cast h)
      · intro h
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
    rw [hset] at hmarkov
    have hz : MeasurableSet {w : Fin n → NonnegativePath | count w = 0} :=
      (measurable_actual_count s a n) (measurableSet_singleton 0)
    have hfun : {w | finiteClockCount s (r := 1) (fun _ => a) n w = 0} =
        {w | count w = 0} := by
      ext w
      simp only [count, mem_ofPred_eq, funext_iff, Pi.zero_apply]
      constructor
      · intro h
        exact h 0
      · intro h i
        have hi : i = 0 := by apply Fin.ext; have := i.isLt; omega
        simpa only [hi] using h
    rw [hfun, ← probReal_compl_eq_one_sub hz]
    simpa only [one_mul, Set.compl_ofPred] using hmarkov
  -- Pass both the zero atom and the first moment to the actual clock law.
  have h := le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hz') hm.2 hle
  have htop : MeasurableSet {v : ℕ → ℝ | v 0 ≤ a} :=
    measurableSet_le (measurable_pi_apply 0) measurable_const
  simpa only [← probReal_compl_eq_one_sub htop, Set.compl_ofPred, not_le] using h

private theorem positive_rpow_envelope {x y u : ℝ}
    (hx : 1 ≤ x) (hxy : x ≤ y) (hu : 0 ≤ u) :
    x ^ (3 / 2 : ℝ) + y + u ≤ 2 * (y + u) ^ (3 / 2 : ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  have hz1 : 1 ≤ y + u := by linarith
  have hxz : x ≤ y + u := by linarith
  have hpow := Real.rpow_le_rpow hx0 hxz (show (0 : ℝ) ≤ 3 / 2 by norm_num)
  have hself : y + u ≤ (y + u) ^ (3 / 2 : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hz1
      (show (1 : ℝ) ≤ 3 / 2 by norm_num)
  linarith

/-- Integrating Armstrong’s positive saddle estimate
`physical_airy_positive_saddle_bound` in Lean retains coefficient `2/3`
for the auxiliary positive diagonal bound. -/
theorem physical_airy_positive_integral_tail_fixed :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      IntegrableOn (fun y => physicalAirySpectralKernel 0 y y) (Ici x) ∧
      (∫ y in Ici x, physicalAirySpectralKernel 0 y y) ≤
        C * Real.exp (-(2 / 3 : ℝ) * x ^ (3 / 2 : ℝ)) := by
  obtain ⟨A, hA, hA_bound⟩ := physical_airy_positive_saddle_bound
  let d : ℝ := 2 / 3
  have hd : 0 < d := by norm_num [d]
  refine ⟨A ^ 2 / d ^ 2, by positivity, ?_⟩
  intro x hx
  have hdiag : IntegrableOn (fun y => physicalAirySpectralKernel 0 y y) (Ici x) := by
    simpa only [neg_neg] using (physical_airy_integral_diagonal_eq (-x)).1
  refine ⟨hdiag, ?_⟩
  have hexp (a : ℝ) : IntegrableOn (fun t : ℝ => Real.exp (-d * t)) (Ioi a) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) a
  have hval (a : ℝ) : (∫ t in Ioi a, Real.exp (-d * t)) = Real.exp (-d * a) / d := by
    simpa only [neg_div, div_neg, neg_neg] using
      integral_exp_mul_Ioi (neg_lt_zero.mpr hd) a
  have hkernel (y : ℝ) (hy : x ≤ y) : physicalAirySpectralKernel 0 y y ≤
      (A ^ 2 * Real.exp (-d * x ^ (3 / 2 : ℝ)) * Real.exp (-d * y)) / d := by
    let B := A ^ 2 * Real.exp (-d * x ^ (3 / 2 : ℝ)) * Real.exp (-d * y)
    -- Square the saddle envelope and split its exponent into three decays.
    have hpoint (u : ℝ) (hu : 0 < u) : physicalAiryProfile (y + u) ^ 2 ≤
        B * Real.exp (-d * u) := by
      have hnonneg : 0 ≤ y + u := by linarith
      have hs := hA_bound (y + u) hnonneg
      have hsquare := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hA.le (Real.exp_nonneg _))).2 hs
      rw [sq_abs] at hsquare
      have he : Real.exp (-(2 / 3 : ℝ) * (y + u) ^ (3 / 2 : ℝ)) ^ 2 ≤
          Real.exp (-d * x ^ (3 / 2 : ℝ)) * Real.exp (-d * y) * Real.exp (-d * u) := by
        rw [pow_two, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hp := positive_rpow_envelope hx hy hu.le
        dsimp [d] at *
        linarith
      calc
        physicalAiryProfile (y + u) ^ 2 ≤ (A * Real.exp (-(2 / 3 : ℝ) * (y + u) ^ (3 / 2 : ℝ))) ^ 2
          := hsquare
        _ = A ^ 2 * Real.exp (-(2 / 3 : ℝ) * (y + u) ^ (3 / 2 : ℝ)) ^ 2 := by ring
        _ ≤ B * Real.exp (-d * u) := by dsimp [B]; nlinarith [mul_nonneg (sq_nonneg A)
          (Real.exp_nonneg (-d * x ^ (3 / 2 : ℝ)))]
    -- Integrate the square in the spectral variable using its accepted integrability.
    have hint := (physical_airy_kernel_diagonal y).1
    have hcomp := integral_mono_ae hint ((hexp 0).const_mul B) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact hpoint u hu)
    have hk : physicalAirySpectralKernel 0 y y =
        ∫ u in Ioi (0 : ℝ), physicalAiryProfile (y + u) ^ 2 := by
      simp only [physicalAirySpectralKernel, lt_self_iff_false, ite_false, zero_mul,
        Real.exp_zero, one_mul, pow_two]
    rw [hk]
    calc
      _ ≤ ∫ u in Ioi (0 : ℝ), B * Real.exp (-d * u) := hcomp
      _ = B / d := by rw [integral_const_mul, hval]; simp only [mul_zero, Real.exp_zero,
        div_eq_mul_inv, one_mul]
      _ = _ := rfl
  -- Integrate the resulting exponential bound over the upper ray.
  have hmajor : IntegrableOn (fun y : ℝ =>
      (A ^ 2 * Real.exp (-d * x ^ (3 / 2 : ℝ)) * Real.exp (-d * y)) / d) (Ici x) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (((hexp x).const_mul (A ^ 2 * Real.exp (-d * x ^ (3 / 2 : ℝ)))).div_const d)
  have hc := integral_mono_ae hdiag hmajor (by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    exact hkernel y hy)
  calc
    _ ≤ ∫ y in Ici x, (A ^ 2 * Real.exp (-d * x ^ (3 / 2 : ℝ)) * Real.exp (-d * y)) / d := hc
    _ = (A ^ 2 / d ^ 2) * Real.exp (-d * x ^ (3 / 2 : ℝ)) * Real.exp (-d * x) := by
      rw [integral_Ici_eq_integral_Ioi, integral_div, integral_const_mul, hval]
      ring
    _ ≤ (A ^ 2 / d ^ 2) * Real.exp (-d * x ^ (3 / 2 : ℝ)) := by
      have he : Real.exp (-d * x) ≤ 1 := by
        rw [← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        nlinarith
      exact mul_le_of_le_one_right (by positivity) he

/-- Choose coefficient `2/3` from the fixed diagonal estimate to recover
the existential-rate interface used in the Lean derivation of the upper
tail asserted in DV Lemma 5.1(iii). -/
theorem physical_airy_positive_integral_tail :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ x : ℝ, 1 ≤ x →
      IntegrableOn (fun y => physicalAirySpectralKernel 0 y y) (Ici x) ∧
      (∫ y in Ici x, physicalAirySpectralKernel 0 y y) ≤
        C * Real.exp (-d * x ^ (3 / 2 : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := physical_airy_positive_integral_tail_fixed
  refine ⟨C, 2 / 3, hC, by norm_num, ?_⟩
  intro x hx
  simpa only [neg_mul] using hbound x hx

/-- For the auxiliary fixed rate, compare the upper event with the Airy
diagonal mean using `detrended_clock_top_gt_le_first_moment` and
`physical_airy_positive_integral_tail_fixed`; below one use the probability
bound. DV Lemma 5.1(iii) asserts the upper tail, and Corollary 5.3
uses the quantitative bound in its large upward-deviation regime. -/
theorem detrended_clock_top_right_tail_fixed :
    ∃ C : ℝ, 0 < C ∧ ∀ (s x : ℝ) (P : ProbabilityMeasure (ℕ → ℝ)),
      0 ≤ x →
      (∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
        Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
          (𝓝 (P.map (fun z (b : Fin (1 * r)) =>
            z (rank (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2) - s ^ 2)))) →
      (P : Measure (ℕ → ℝ)).real {v | x < v 0} ≤
        C * Real.exp (-(2 / 3 : ℝ) * x ^ (3 / 2 : ℝ)) := by
  obtain ⟨A, hA, hupper⟩ := physical_airy_positive_integral_tail_fixed
  refine ⟨A + Real.exp (2 / 3 : ℝ), by positivity, ?_⟩
  intro s x P hx hP
  have he : 0 ≤ Real.exp (-(2 / 3 : ℝ) * x ^ (3 / 2 : ℝ)) := Real.exp_nonneg _
  by_cases h : 1 ≤ x
  · have hmoment := detrended_clock_top_gt_le_first_moment s x P hP
    exact hmoment.trans ((hupper x h).2.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
        (Real.exp_pos (2 / 3 : ℝ)).le) he))
  · have hxpow : x ^ (3 / 2 : ℝ) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow hx (le_of_not_ge h)
        (show (0 : ℝ) ≤ 3 / 2 by norm_num)
    have hexp : Real.exp (-(2 / 3 : ℝ)) ≤
        Real.exp (-(2 / 3 : ℝ) * x ^ (3 / 2 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hone : 1 ≤ Real.exp (2 / 3 : ℝ) *
        Real.exp (-(2 / 3 : ℝ) * x ^ (3 / 2 : ℝ)) := by
      have hh := mul_le_mul_of_nonneg_left hexp (Real.exp_pos (2 / 3 : ℝ)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hh
      exact hh
    have hC : Real.exp (2 / 3 : ℝ) ≤ A + Real.exp (2 / 3 : ℝ) := by linarith
    exact measureReal_le_one.trans
      (hone.trans (mul_le_mul_of_nonneg_right hC he))

/-- These actual top-clock bounds supply the marginals for both long-time uses
of DV Lemma 5.1(iii) in Lemma 6.1. DV states a cubic lower tail; this auxiliary
lower bound has exponent 3/2, from the finite Bernoulli product and the
integrated-diagonal mean. The upper bound uses the first-moment comparison and
integration of Armstrong's positive saddle estimate. -/
theorem detrended_clock_top_tails :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ (s x : ℝ) (P : ProbabilityMeasure (ℕ → ℝ)),
      0 ≤ x →
      (∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
        Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
          (𝓝 (P.map (fun z (b : Fin (1 * r)) =>
            z (rank (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2) - s ^ 2)))) →
      (P : Measure (ℕ → ℝ)).real {v | x < v 0} ≤ C * Real.exp (-d * x ^ (3 / 2 : ℝ)) ∧
      (P : Measure (ℕ → ℝ)).real {v | v 0 ≤ -x} ≤ C * Real.exp (-d * x ^ (3 / 2 : ℝ)) := by
  obtain ⟨A, a, hA, ha, hupper⟩ := physical_airy_positive_integral_tail
  obtain ⟨B, b, hB, hb, hlower⟩ := detrended_clock_top_lower_tail
  let d := min a b
  have hd : 0 < d := lt_min ha hb
  refine ⟨A + B + Real.exp d, d, by positivity, hd, ?_⟩
  intro s x P hx hP
  have hp : 0 ≤ x ^ (3 / 2 : ℝ) := Real.rpow_nonneg hx _
  have haexp : Real.exp (-a * x ^ (3 / 2 : ℝ)) ≤ Real.exp (-d * x ^ (3 / 2 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have := min_le_left a b
    dsimp [d]
    nlinarith
  have hbexp : Real.exp (-b * x ^ (3 / 2 : ℝ)) ≤ Real.exp (-d * x ^ (3 / 2 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have := min_le_right a b
    dsimp [d]
    nlinarith
  have he := Real.exp_pos (-d * x ^ (3 / 2 : ℝ))
  constructor
  -- Above one, use the actual first moment; below one, use unit probability.
  · by_cases h : 1 ≤ x
    · have hm := mul_le_mul_of_nonneg_left haexp hA.le
      have hc : A ≤ A + B + Real.exp d := by linarith [Real.exp_pos d]
      exact (detrended_clock_top_gt_le_first_moment s x P hP).trans
        ((hupper x h).2.trans (hm.trans (mul_le_mul_of_nonneg_right hc he.le)))
    · have hxpow : x ^ (3 / 2 : ℝ) ≤ 1 := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow hx (le_of_not_ge h)
          (show (0 : ℝ) ≤ 3 / 2 by norm_num)
      have hexp : Real.exp (-d) ≤ Real.exp (-d * x ^ (3 / 2 : ℝ)) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      have hone : 1 ≤ Real.exp d * Real.exp (-d * x ^ (3 / 2 : ℝ)) := by
        have hh := mul_le_mul_of_nonneg_left hexp (Real.exp_pos d).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hh
        exact hh
      have hc : Real.exp d ≤ A + B + Real.exp d := by linarith
      exact measureReal_le_one.trans (hone.trans (mul_le_mul_of_nonneg_right hc he.le))
  · have hm := mul_le_mul_of_nonneg_left hbexp hB.le
    have hc : B ≤ A + B + Real.exp d := by linarith [Real.exp_pos d]
    exact (hlower s x P hx hP).trans (hm.trans (mul_le_mul_of_nonneg_right hc he.le))

end PathLaws.DL
