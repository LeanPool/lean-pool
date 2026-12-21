/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryActualClockCountLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryTopClockTails
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FredholmBlockFactorization
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryRayCoefficientLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryHermiteRayBernoulli
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryAllOrderRayMoments
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryOneTimeGram

/-! # DV airy actual clock factorial -/

@[expose] public section

open Filter MeasureTheory Set
open ProbabilityTheory
open scoped BigOperators Topology NNReal

namespace PathLaws.DL

/-- The accepted centered MGF estimate transfers to the actual clock by the
finite count identity above. The estimate is the bounded Bernoulli-sum step
in DV Lemma 5.2. -/
theorem finite_actual_clock_centered_mgf (s u z : ℝ) (n : ℕ) (hn : 0 < n)
    (ht : 0 < Real.toNNReal (1 + 2 * s * (n : ℝ) ^ (-(1 / 3 : ℝ)))) :
    let C (w : Fin n → NonnegativePath) : ℝ :=
      (finiteClockCount s (r := 1) (fun _ => u) n w 0 : ℝ)
    let μ : Measure (Fin n → NonnegativePath) := brownianMelonLaw n
    let m := ∫ w, C w ∂μ
    Integrable C μ ∧ Integrable (fun w => C w ^ 2) μ ∧
      Integrable (fun w => Real.exp (z * (C w - m))) μ ∧
      (∫ w, Real.exp (z * (C w - m)) ∂μ) ≤
        Real.exp (Var[C; μ] * (Real.exp |z| - 1 - |z|)) := by
  classical
  let t : ℕ → ℝ≥0 := fun _ => Real.toNNReal
    (1 + 2 * s * (n : ℝ) ^ (-(1 / 3 : ℝ)))
  let center := 2 * Real.sqrt n + 2 * s * (n : ℝ) ^ (1 / 6 : ℝ)
  let scale := Real.sqrt ((n : ℝ) ^ (-(1 / 3 : ℝ)))
  let b := (center + scale * (u - s ^ 2)) / Real.sqrt (t 0 : ℝ)
  let C (w : Fin n → NonnegativePath) : ℝ :=
    (finiteClockCount s (r := 1) (fun _ => u) n w 0 : ℝ)
  let μ : Measure (Fin n → NonnegativePath) := brownianMelonLaw n
  let m := ∫ w, C w ∂μ
  have hcount := finite_actual_clock_count_eq_normalized_ray_count s u n hn ht
  have hmgf := PathLaws.brownian_melon_normalized_ray_count_centered_mgf n t ht b z
  have hcount' (w : Fin n → NonnegativePath) :
      finiteClockCount s (r := 1) (fun _ => u) n w 0 =
        (Finset.univ.filter (fun i : Fin n =>
          b < w i (t 0) / Real.sqrt (t 0 : ℝ))).card := by
    simpa only [t, center, scale, b] using congrFun hcount w
  dsimp only [C, μ, m]
  simpa only [hcount'] using hmgf

/-- The first two factorial moments of the finite count at the actual
detrended threshold converge to the physical Airy ray integrals. This is the
specialization of `tendsto_brownian_edge_ray_factorial_moments` at `-a`. -/
theorem finite_actual_clock_ray_factorial_moments (s a : ℝ) :
    let C (n : ℕ) (w : Fin n → NonnegativePath) :=
      finiteClockCount s (r := 1) (fun _ => a) n w 0
    let K := physicalAirySpectralKernel 0
    IntegrableOn (fun x => K x x) (Ici a) ∧
    IntegrableOn (fun p : ℝ × ℝ => K p.1 p.1 * K p.2 p.2 - (K p.1 p.2)^2)
      (Ici a ×ˢ Ici a) (volume.prod volume) ∧
    (∀ᶠ n in atTop, Integrable (fun w => (C n w : ℝ)) (brownianMelonLaw n : Measure _) ∧
      Integrable (fun w => (C n w : ℝ) * ((C n w : ℝ) - 1))
        (brownianMelonLaw n : Measure _)) ∧
    Tendsto (fun n => ∫ w, (C n w : ℝ) ∂(brownianMelonLaw n : Measure _)) atTop
      (𝓝 (∫ x in Ici a, K x x)) ∧
    Tendsto (fun n => ∫ w, (C n w : ℝ) * ((C n w : ℝ) - 1)
      ∂(brownianMelonLaw n : Measure _)) atTop
      (𝓝 (∫ p in Ici a ×ˢ Ici a,
        (K p.1 p.1 * K p.2 p.2 - (K p.1 p.2)^2) ∂(volume.prod volume))) := by
  -- The accepted ray theorem uses the negative of the threshold as parameter.
  simpa only [finiteClockCount, neg_neg] using
    (tendsto_brownian_edge_ray_factorial_moments s (-a)).2

/-- The actual finite-clock ray counts have eventually uniformly bounded first
moments. This is the first-moment consequence of
`finite_actual_clock_ray_factorial_moments`. -/
theorem finite_actual_clock_ray_first_moment_eventually_bounded (s a : ℝ) :
    ∃ B : ℝ, ∀ᶠ n in atTop,
      (∫ w, (finiteClockCount s (r := 1) (fun _ => a) n w 0 : ℝ)
        ∂(brownianMelonLaw n : Measure _)) ≤ B := by
  refine ⟨(∫ x in Ici a, physicalAirySpectralKernel 0 x x) + 1, ?_⟩
  have h := (finite_actual_clock_ray_factorial_moments s a).2.2.2.1
  exact (h.eventually (Iio_mem_nhds (lt_add_one _))).mono fun _ hn => hn.le

/-- The first two limits in `finite_actual_clock_ray_factorial_moments`
give an eventual bound on the finite count's second moment. -/
theorem finite_actual_clock_ray_second_moment_eventually_bounded (s a : ℝ) :
    ∃ B : ℝ, ∀ᶠ n in atTop,
      Integrable (fun w => (finiteClockCount s (r := 1) (fun _ => a) n w 0 : ℝ)^2)
        (brownianMelonLaw n : Measure _) ∧
      (∫ w, (finiteClockCount s (r := 1) (fun _ => a) n w 0 : ℝ)^2
        ∂(brownianMelonLaw n : Measure _)) ≤ B := by
  let A := ∫ x in Ici a, physicalAirySpectralKernel 0 x x
  let D := ∫ p in Ici a ×ˢ Ici a,
    (physicalAirySpectralKernel 0 p.1 p.1 * physicalAirySpectralKernel 0 p.2 p.2 -
      (physicalAirySpectralKernel 0 p.1 p.2)^2) ∂(volume.prod volume)
  refine ⟨A + D + 2, ?_⟩
  have h := finite_actual_clock_ray_factorial_moments s a
  have hm := h.2.2.2.1.eventually (Iio_mem_nhds (lt_add_one A))
  have hf := h.2.2.2.2.eventually (Iio_mem_nhds (lt_add_one D))
  filter_upwards [h.2.2.1, hm, hf] with n hi hm hf
  let C (w : Fin n → NonnegativePath) : ℝ :=
    (finiteClockCount s (r := 1) (fun _ => a) n w 0 : ℝ)
  -- Add the two integrable factorial terms to recover the square.
  have heq : (fun w => C w ^ 2) = (fun w => C w * (C w - 1) + C w) := by
    funext w
    ring
  rw [heq]
  refine ⟨hi.2.add hi.1, ?_⟩
  rw [integral_add hi.2 hi.1]
  change (∫ w, C w * (C w - 1) ∂(brownianMelonLaw n : Measure _)) +
    (∫ w, C w ∂(brownianMelonLaw n : Measure _)) ≤ A + D + 2
  linarith

/-- The centered estimate `finite_actual_clock_centered_mgf`, together with
the first two factorial limits, bounds each nonnegative exponential moment
uniformly for all sufficiently large finite clocks. -/
theorem finite_actual_clock_exp_moment_eventually_bounded (s a z : ℝ) (hz : 0 ≤ z) :
    ∃ B : ℝ, ∀ᶠ n in atTop,
      Integrable (fun w => Real.exp (z * (finiteClockCount s (r := 1)
        (fun _ => a) n w 0 : ℝ))) (brownianMelonLaw n : Measure _) ∧
      (∫ w, Real.exp (z * (finiteClockCount s (r := 1)
        (fun _ => a) n w 0 : ℝ)) ∂(brownianMelonLaw n : Measure _)) ≤ B := by
  obtain ⟨M, hM⟩ := finite_actual_clock_ray_first_moment_eventually_bounded s a
  obtain ⟨V, hV⟩ := finite_actual_clock_ray_second_moment_eventually_bounded s a
  let q := Real.exp z - 1 - z
  have hq : 0 ≤ q := by dsimp [q]; have h := Real.add_one_le_exp z; linarith
  -- The rescaled clock tends to one, hence is eventually positive.
  have hhlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have htlim : Tendsto (fun n : ℕ => 1 + 2 * s * (n : ℝ) ^ (-(1 / 3 : ℝ)))
      atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hhlim.const_mul (2 * s))
  have ht := htlim.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  refine ⟨Real.exp (z * M) * Real.exp (V * q), ?_⟩
  filter_upwards [hM, hV, ht, eventually_gt_atTop 0] with n hm hv ht hn
  let C (w : Fin n → NonnegativePath) : ℝ :=
    (finiteClockCount s (r := 1) (fun _ => a) n w 0 : ℝ)
  let μ : Measure (Fin n → NonnegativePath) := brownianMelonLaw n
  let m := ∫ w, C w ∂μ
  have hg := finite_actual_clock_centered_mgf s a z n hn (Real.toNNReal_pos.mpr ht)
  change Integrable C μ ∧ Integrable (fun w => C w ^ 2) μ ∧
    Integrable (fun w => Real.exp (z * (C w - m))) μ ∧
      (∫ w, Real.exp (z * (C w - m)) ∂μ) ≤
        Real.exp (Var[C; μ] * (Real.exp |z| - 1 - |z|)) at hg
  -- Uncenter the exponential, retaining its integrability.
  have heq : (fun w => Real.exp (z * C w)) =
      (fun w => Real.exp (z * m) * Real.exp (z * (C w - m))) := by
    funext w
    rw [← Real.exp_add]
    congr 1
    ring
  change Integrable (fun w => Real.exp (z * C w)) μ ∧
    (∫ w, Real.exp (z * C w) ∂μ) ≤ _
  rw [heq]
  refine ⟨hg.2.2.1.const_mul _, ?_⟩
  rw [integral_const_mul]
  -- Bound the variance by the second moment and use the nonnegative rate.
  have hvar : Var[C; μ] ≤ V :=
    (variance_le_expectation_sq hg.1.aestronglyMeasurable).trans hv.2
  have hbound : (∫ w, Real.exp (z * (C w - m)) ∂μ) ≤ Real.exp (V * q) := by
    refine hg.2.2.2.trans ?_
    apply Real.exp_le_exp.mpr
    simpa only [abs_of_nonneg hz] using mul_le_mul_of_nonneg_right hvar hq
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm hz)) hbound
    (integral_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le

/-- Measurability of the singleton fiber count used in
`detrended_ordered_clock_count_pgf`. -/
theorem measurable_finite_actual_clock_ray_count (s a : ℝ) (n : ℕ) :
    Measurable (fun w => finiteClockCount s (r := 1) (fun _ => a) n w 0) := by
  classical
  rw [show (fun w => finiteClockCount s (r := 1) (fun _ => a) n w 0) = fun w => ∑ i : Fin n,
    if a - s ^ 2 < (w i (Real.toNNReal (1 + 2 * s * (n : ℝ) ^ (-(1 / 3 : ℝ)))) -
      (2 * Real.sqrt n + 2 * s * (n : ℝ) ^ (1 / 6 : ℝ))) /
      Real.sqrt ((n : ℝ) ^ (-(1 / 3 : ℝ))) then (1 : ℕ) else 0 by
    funext w
    exact (Finset.sum_boole (R := ℕ) _ _).symm]
  apply Finset.measurable_sum _ fun i _ => measurable_const.ite ?_ measurable_const
  exact measurableSet_lt measurable_const
    ((((ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)).sub_const _).div_const _)

/-- The actual ranked count atoms have every nonnegative exponential moment.
This combines the atom limits in `detrended_ordered_clock_count_pgf` with
`finite_actual_clock_exp_moment_eventually_bounded`. -/
theorem actual_clock_weighted_count_atoms_summable (s : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (a : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2) - s ^ 2))))
    (a z : ℝ) (hz : 0 ≤ z) :
    Summable (fun k : ℕ => Real.exp (z * (k : ℝ)) *
      (P : Measure (ℕ → ℝ)).real {v | {i | a < v i}.ncard = k}) := by
  classical
  obtain ⟨B, hB⟩ := finite_actual_clock_exp_moment_eventually_bounded s a z hz
  let p (k : ℕ) := (P : Measure (ℕ → ℝ)).real {v | {i | a < v i}.ncard = k}
  let C (n : ℕ) (w : Fin n → NonnegativePath) :=
    finiteClockCount s (r := 1) (fun _ => a) n w 0
  have hC (n : ℕ) : Measurable (C n) := measurable_finite_actual_clock_ray_count s a n
  -- Specialize the joint count atom limit to the singleton clock.
  have hatom (k : ℕ) : Tendsto (fun n =>
      (brownianMelonLaw n : Measure (Fin n → NonnegativePath)).real {w | C n w = k})
      atTop (𝓝 (p k)) := by
    have h := (detrended_ordered_clock_count_pgf s P hP (r := 1) (fun _ => a)).2.2.1 (fun _ => k)
    have he (n : ℕ) : {w | finiteClockCount s (r := 1) (fun _ => a) n w = fun _ => k} =
        {w | C n w = k} := by
      ext w
      constructor
      · intro hw
        exact congrFun hw 0
      · intro hw
        funext i
        fin_cases i
        exact hw
    simp only [he] at h
    simpa only [p, funext_iff, Nat.one_mul, Fin.forall_fin_one] using h
  apply summable_of_sum_le (fun k => mul_nonneg (Real.exp_pos _).le (measureReal_nonneg)) (c := B)
  intro S
  have hlim : Tendsto (fun n => ∑ k ∈ S, Real.exp (z * (k : ℝ)) *
      (brownianMelonLaw n : Measure (Fin n → NonnegativePath)).real {w | C n w = k})
      atTop (𝓝 (∑ k ∈ S, Real.exp (z * (k : ℝ)) * p k)) :=
    tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul (hatom k)
  apply le_of_tendsto hlim
  filter_upwards [hB] with n hn
  let μ : Measure (Fin n → NonnegativePath) := brownianMelonLaw n
  let E (k : ℕ) : Set (Fin n → NonnegativePath) := {w | C n w = k}
  have hE (k : ℕ) : MeasurableSet (E k) := hC n (measurableSet_singleton k)
  have hI (k : ℕ) : Integrable ((E k).indicator (fun _ => Real.exp (z * (k : ℝ)))) μ :=
    (integrable_const _).indicator (hE k)
  -- At most one fiber contributes, and its weight is the count exponential.
  have hpoint (w : Fin n → NonnegativePath) :
      (∑ k ∈ S, (E k).indicator (fun _ => Real.exp (z * (k : ℝ))) w) ≤
        Real.exp (z * (C n w : ℝ)) := by
    by_cases hw : C n w ∈ S
    · rw [Finset.sum_eq_single (C n w)]
      · simp [E]
      · intro k _ hk
        exact Set.indicator_of_notMem (show w ∉ E k from Ne.symm hk) _
      · exact fun h => (h hw).elim
    · have he : (∑ k ∈ S, (E k).indicator (fun _ => Real.exp (z * (k : ℝ))) w) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        apply Set.indicator_of_notMem
        intro h
        exact hw (h ▸ hk)
      rw [he]
      exact (Real.exp_pos _).le
  -- Integrate the indicators and apply the uniform finite-clock moment bound.
  calc
    _ = ∫ w, ∑ k ∈ S, (E k).indicator (fun _ => Real.exp (z * (k : ℝ))) w ∂μ := by
      rw [integral_finsetSum _ (fun k _ => hI k)]
      apply Finset.sum_congr rfl
      intro k _
      rw [integral_indicator_const _ (hE k), smul_eq_mul, mul_comm]
    _ ≤ ∫ w, Real.exp (z * (C n w : ℝ)) ∂μ :=
      integral_mono (integrable_finsetSum _ fun k _ => hI k) hn.1 hpoint
    _ ≤ B := hn.2

/-- Integrability of the actual ray exponential, obtained by pushing the count
to ℕ and using `actual_clock_weighted_count_atoms_summable`. -/
theorem actual_clock_ray_exp_integrable (s : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (a : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2) - s ^ 2))))
    (a z : ℝ) (hz : 0 ≤ z) :
    Integrable (fun v : ℕ → ℝ => Real.exp (z * ({i | a < v i}.ncard : ℝ)))
      (P : Measure (ℕ → ℝ)) := by
  let C (v : ℕ → ℝ) := {i | a < v i}.ncard
  let ν := (P : Measure (ℕ → ℝ)).map C
  let f (k : ℕ) := Real.exp (z * (k : ℝ))
  have hC : Measurable C :=
    measurable_ncard.comp (measurable_set_iff.mpr fun i =>
      measurableSet_setOfPred.mp (measurableSet_lt measurable_const (measurable_pi_apply i)))
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have hatom (k : ℕ) : ν.real {k} = (P : Measure _).real {v | C v = k} := by
    rw [measureReal_def, measureReal_def, Measure.map_apply hC (measurableSet_singleton k)]
    rfl
  have hi : Integrable f ν := by
    rw [← Measure.sum_smul_dirac ν]
    apply integrable_sum_dirac (fun _ => measure_ne_top _ _)
    simpa only [← measureReal_def, hatom, C, f, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_comm] using
      actual_clock_weighted_count_atoms_summable s P hP a z hz
  exact (integrable_map_measure hi.aestronglyMeasurable hC.aemeasurable).mp hi

/-- The normalized determinant coefficients of the actual one-clock upper
ray are absolutely summable after every positive geometric weighting. This is
the determinant majorant needed for extracting the actual-clock factorial
correlations from the count PGF; the envelope is the physical Airy bound from
`physicalAirySpectralKernel_shared_bound`, and the coefficient estimate is
`summable_abs_fredholm_coefficients`. -/
theorem actual_clock_upper_ray_weighted_coefficients_summable
    (a R : ℝ) (hR : 0 < R) :
    let X := Fin 1 × ℝ
    let μ : Measure X := (Measure.count : Measure (Fin 1)).prod (volume.restrict (Ioi a))
    (∀ m : ℕ, Integrable (fun x : Fin m → X =>
      (Matrix.of fun i j => physicalAirySpectralKernel 0 (x i).2 (x j).2).det)
      (Measure.pi fun _ => μ)) ∧
    Summable (fun m : ℕ => R ^ m * |(-1 : ℝ)^m / m.factorial *
      ∫ x : Fin m → X,
        (Matrix.of fun i j => physicalAirySpectralKernel 0 (x i).2 (x j).2).det
        ∂(Measure.pi fun _ => μ)|) := by
  classical
  let X := Fin 1 × ℝ
  let μ : Measure X := (Measure.count : Measure (Fin 1)).prod (volume.restrict (Ioi a))
  let K (x y : X) := physicalAirySpectralKernel 0 x.2 y.2
  let KR (x y : X) := R * K x y
  let w (x : X) := Real.exp (-x.2)
  have hwpos (x : X) : 0 < w x := Real.exp_pos _
  have hwline : IntegrableOn (fun x : ℝ => Real.exp (-x)^2) (Ioi a) := by
    convert integrableOn_exp_mul_Ioi (show -2 < 0 by norm_num) a using 1
    ext x
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hw : Integrable (fun x : X => w x ^ 2) μ := by
    simpa only [μ, w, one_mul] using
      (integrable_const (μ := (Measure.count : Measure (Fin 1))) (1 : ℝ)).mul_prod hwline
  obtain ⟨B, hB, hentry⟩ := physicalAirySpectralKernel_shared_bound
    (c := 1) (δ := 3) (by norm_num) (by norm_num)
  have hK : Measurable (fun p : X × X => K p.1 p.2) := by
    exact measurable_physicalAiry_entry (measurable_const)
      (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd)
  have hKR : Measurable (fun p : X × X => KR p.1 p.2) := hK.const_mul R
  have hIntegrable (m : ℕ) : Integrable (fun x : Fin m → X =>
      (Matrix.of fun i j => K (x i) (x j)).det) (Measure.pi fun _ => μ) :=
    integrable_fredholm_determinant μ K hK w hwpos hw B hB
      (fun x y => by
        simpa only [K, w, neg_one_mul] using hentry 0 x.2 y.2 (Or.inl (le_of_eq rfl))) m
  have hbound (x y : X) : |KR x y| ≤ (R * B) * w x * w y := by
    have h := hentry 0 x.2 y.2 (Or.inl (le_of_eq rfl))
    dsimp [KR, K, w]
    rw [abs_mul, abs_of_pos hR]
    calc
      R * |physicalAirySpectralKernel 0 x.2 y.2| ≤ R * (B * Real.exp (-x.2) * Real.exp (-y.2)) := by
        have h' : |physicalAirySpectralKernel 0 x.2 y.2| ≤ B * Real.exp (-x.2) * Real.exp (-y.2)
          := by
          simpa only [neg_one_mul] using h
        exact mul_le_mul_of_nonneg_left h' hR.le
      _ = (R * B) * Real.exp (-x.2) * Real.exp (-y.2) := by ring
  have hsum := (summable_abs_fredholm_coefficients μ KR hKR w hwpos hw
    (R * B) (mul_nonneg hR.le hB) hbound).2
  have hcoeff (m : ℕ) :
      |(-1 : ℝ)^m / m.factorial *
        ∫ x : Fin m → X, (Matrix.of fun i j => KR (x i) (x j)).det
          ∂(Measure.pi fun _ => μ)| =
      R ^ m * |(-1 : ℝ)^m / m.factorial *
        ∫ x : Fin m → X,
          (Matrix.of fun i j => K (x i) (x j)).det
          ∂(Measure.pi fun _ => μ)| := by
    have hdet (x : Fin m → X) :
        (Matrix.of fun i j => KR (x i) (x j)).det =
          R ^ m * (Matrix.of fun i j => K (x i) (x j)).det := by
      rw [show (Matrix.of fun i j => KR (x i) (x j)) =
          R • (Matrix.of fun i j => K (x i) (x j)) by
            ext i j
            change R * physicalAirySpectralKernel 0 (x i).2 (x j).2 =
              R * physicalAirySpectralKernel 0 (x i).2 (x j).2
            rfl]
      rw [Matrix.det_smul]
      simp
    have hi : (∫ x : Fin m → X, (Matrix.of fun i j => KR (x i) (x j)).det
          ∂(Measure.pi fun _ => μ)) =
        R ^ m * ∫ x : Fin m → X, (Matrix.of fun i j => K (x i) (x j)).det
          ∂(Measure.pi fun _ => μ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      exact hdet x
    rw [hi]
    simp only [abs_mul, abs_of_nonneg (pow_nonneg hR.le _)]
    ring
  refine ⟨?_, ?_⟩
  · intro m
    exact hIntegrable m
  · simpa only [hcoeff] using hsum

/-- The actual one-clock upper-ray Fredholm determinant is integrable at each
finite degree, by the same separable Airy envelope. This is the unweighted
integrability half required alongside coefficient summability. It applies
`physicalAirySpectralKernel_shared_bound` through
`integrable_fredholm_determinant`. -/
theorem actual_clock_upper_ray_determinant_integrable (a : ℝ) (m : ℕ) :
    let X := Fin 1 × ℝ
    let μ : Measure X := (Measure.count : Measure (Fin 1)).prod (volume.restrict (Ioi a))
    Integrable (fun x : Fin m → X =>
      (Matrix.of fun i j => physicalAirySpectralKernel 0 (x i).2 (x j).2).det)
      (Measure.pi fun _ => μ) := by
  -- The separable determinant envelope provides integrability at every degree.
  classical
  let X := Fin 1 × ℝ
  let μ : Measure X := (Measure.count : Measure (Fin 1)).prod (volume.restrict (Ioi a))
  let K (x y : X) := physicalAirySpectralKernel 0 x.2 y.2
  let w (x : X) := Real.exp (-x.2)
  have hwpos (x : X) : 0 < w x := Real.exp_pos _
  have hwline : IntegrableOn (fun x : ℝ => Real.exp (-x)^2) (Ioi a) := by
    convert integrableOn_exp_mul_Ioi (show -2 < 0 by norm_num) a using 1
    ext x
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hw : Integrable (fun x : X => w x ^ 2) μ := by
    simpa only [μ, w, one_mul] using
      (integrable_const (μ := (Measure.count : Measure (Fin 1))) (1 : ℝ)).mul_prod hwline
  obtain ⟨B, hB, hentry⟩ := physicalAirySpectralKernel_shared_bound
    (c := 1) (δ := 3) (by norm_num) (by norm_num)
  have hK : Measurable (fun p : X × X => K p.1 p.2) := by
    exact measurable_physicalAiry_entry measurable_const
      (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd)
  have hbound (x y : X) : |K x y| ≤ B * w x * w y := by
    simpa only [K, w, neg_one_mul] using hentry 0 x.2 y.2 (Or.inl (le_of_eq rfl))
  exact (integrable_fredholm_determinant μ K hK w hwpos hw B hB hbound m)

/-- Bounded column weights preserve absolute Fredholm coefficient domination
on the strict upper ray. This uses `physical_airy_one_time_gram` and
`actual_clock_upper_ray_weighted_coefficients_summable`. -/
theorem actual_clock_weighted_ray_determinants_summable (a M R : ℝ)
    (hM : 0 < M) (hR : 0 < R) (w : ℝ → ℝ) (hw : Measurable w)
    (hb : ∀ x, |w x| ≤ M) :
    let X := Fin 1 × ℝ
    let μ : Measure X := Measure.count.prod (volume.restrict (Ioi a))
    let D (m : ℕ) (v : Fin m → X) :=
      (∏ i, w (v i).2) * (Matrix.of fun i j =>
        physicalAirySpectralKernel 0 (v i).2 (v j).2).det
    (∀ m, Integrable (D m) (Measure.pi fun _ => μ)) ∧
      Summable (fun m => R^m * |(-1 : ℝ)^m / m.factorial *
        ∫ v, D m v ∂(Measure.pi fun _ => μ)|) := by
  classical
  intro X μ D
  let K (m : ℕ) (v : Fin m → X) := (Matrix.of fun i j =>
    physicalAirySpectralKernel 0 (v i).2 (v j).2).det
  have h₀ (m : ℕ) (v : Fin m → X) : 0 ≤ K m v := by
    simpa only [K, physicalAirySpectralKernel, physicalAiryProfile, lt_self_iff_false, ite_false,
      zero_mul,
      Real.exp_zero, one_mul] using (physical_airy_one_time_gram (fun i => (v i).2)).2.2.2
  obtain ⟨hi, hs⟩ := actual_clock_upper_ray_weighted_coefficients_summable a (R * M)
    (mul_pos hR hM)
  -- Dominate the weighted density by the unweighted nonnegative Gram determinant.
  have hd (m : ℕ) (v : Fin m → X) : ‖D m v‖ ≤ M^m * K m v := by
    change ‖(∏ i, w (v i).2) * K m v‖ ≤ _
    simp only [Real.norm_eq_abs, abs_mul, Finset.abs_prod, abs_of_nonneg (h₀ m v)]
    apply mul_le_mul_of_nonneg_right _ (h₀ m v)
    calc
      _ ≤ ∏ _ : Fin m, M := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        (fun i _ => hb (v i).2)
      _ = M^m := by simp
  have hI (m : ℕ) : Integrable (D m) (Measure.pi fun _ => μ) := by
    refine ((hi m).const_mul (M^m)).mono' ?_ (ae_of_all _ (hd m))
    have hK : Measurable (K m) := by
      dsimp only [K]
      rw [show (fun v : Fin m → X => (Matrix.of fun i j =>
          physicalAirySpectralKernel 0 (v i).2 (v j).2).det) =
          fun v => ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) *
            ∏ i, physicalAirySpectralKernel 0 (v (σ i)).2 (v i).2 by
        funext v
        simp only [Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]]
      exact Finset.measurable_sum _ fun σ _ =>
        (Finset.measurable_prod _ fun i _ => measurable_physicalAiry_entry measurable_const
          ((measurable_pi_apply (σ i)).snd) ((measurable_pi_apply i).snd)).const_mul _
    exact ((Finset.measurable_prod _ fun j _ => hw.comp (measurable_pi_apply j).snd).mul
      hK).aestronglyMeasurable
  refine ⟨hI, hs.of_nonneg_of_le (fun _ => by positivity) fun m => ?_⟩
  -- Integrate the pointwise majorant and absorb M into the geometric radius.
  have hnorm : |∫ v, D m v ∂(Measure.pi fun _ => μ)| ≤
      M^m * (∫ v, K m v ∂(Measure.pi fun _ => μ)) := by
    rw [← integral_const_mul]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono (hI m).norm ((hi m).const_mul _) (hd m))
  have hKn : 0 ≤ ∫ v, K m v ∂(Measure.pi fun _ => μ) := integral_nonneg (h₀ m)
  change R ^ m * |(-1 : ℝ)^m / m.factorial * ∫ v, D m v ∂(Measure.pi fun _ => μ)| ≤
    (R * M) ^ m * |(-1 : ℝ)^m / m.factorial * ∫ v, K m v ∂(Measure.pi fun _ => μ)|
  simp only [abs_mul, abs_of_nonneg hKn, mul_pow]
  calc
    _ ≤ R^m * (|(-1 : ℝ)^m / m.factorial| *
        (M^m * ∫ v, K m v ∂(Measure.pi fun _ => μ))) := by gcongr
    _ = _ := by ring

end PathLaws.DL
