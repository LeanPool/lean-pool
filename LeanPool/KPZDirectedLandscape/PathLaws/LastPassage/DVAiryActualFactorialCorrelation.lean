/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.Order.Interval.Set.Nat
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryActualClockFactorial
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # DV airy actual factorial correlation -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace PathLaws.DL

/-- The Fredholm generating function of `detrended_ordered_clock_count_pgf`,
written as an expectation of the actual ranked counts at the same clock.
The kernel is the one-time restriction of DV Eq. (3). -/
theorem detrended_ordered_clock_count_pgf_integral (s : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (a : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2) - s ^ 2))))
    {r : ℕ} (u z : Fin (1 * r) → ℝ) (hz : ∀ j, 0 < z j) (hz₁ : ∀ j, z j ≤ 1) :
    let X := Fin 1 × ℝ
    let μ : Measure X := Measure.count.prod volume
    let K (x y : X) := physicalAirySpectralKernel 0 x.2 y.2 *
      (1 - ∏ j : Fin r, if u (finProdFinEquiv (y.1, j)) < y.2
        then z (finProdFinEquiv (y.1, j)) else 1)
    let F (v : ℕ → ℝ) := ∏ j, z j ^ {i | u j < v i}.ncard
    Integrable F (P : Measure _) ∧
      (∀ m, Integrable (fun v : Fin m → X => (Matrix.of fun i j => K (v i) (v j)).det)
        (Measure.pi fun _ => μ)) ∧
      (∫ v, F v ∂(P : Measure _)) =
        ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
          ∫ v : Fin m → X, (Matrix.of fun i j => K (v i) (v j)).det
            ∂(Measure.pi fun _ => μ) := by
  classical
  intro X μ K F
  let C (v : ℕ → ℝ) (j : Fin (1 * r)) := {i | u j < v i}.ncard
  let G (c : Fin (1 * r) → ℕ) := ∏ j, z j ^ c j
  let ν := (P : Measure (ℕ → ℝ)).map C
  have hC : Measurable C := Measurable.of_eval fun j =>
    measurable_ncard.comp (measurable_set_iff.mpr fun i =>
      measurableSet_setOfPred.mp (measurableSet_lt measurable_const (measurable_pi_apply i)))
  have hG : Measurable G := measurable_of_countable G
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  -- Each factor is in [0, 1], so the product is integrable under the count law.
  have hi : Integrable G ν := by
    refine (integrable_const (1 : ℝ)).mono' hG.aestronglyMeasurable (ae_of_all _ fun c => ?_)
    have h₀ (j : Fin (1 * r)) : 0 ≤ z j ^ c j := pow_nonneg (hz j).le _
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ => h₀ j)]
    exact Finset.prod_le_one₀ (fun j _ => h₀ j) (fun j _ => pow_le_one₀ (hz j).le (hz₁ j))
  have hfi : Integrable F (P : Measure _) :=
    (integrable_map_measure hi.aestronglyMeasurable hC.aemeasurable).mp hi
  have h := (detrended_ordered_clock_count_pgf s P hP u).2.2.2 z hz hz₁
  refine ⟨hfi, h.1, ?_⟩
  -- The pushforward's singleton masses are the count atoms in the checked PGF.
  change (∫ v, G (C v) ∂(P : Measure _)) = _
  rw [← integral_map hC.aemeasurable hi.aestronglyMeasurable, integral_countable hi]
  have hatom (c : Fin (1 * r) → ℕ) : ν.real {c} = (P : Measure _).real {v | C v = c} := by
    rw [measureReal_def, measureReal_def, Measure.map_apply hC (measurableSet_singleton c)]
    rfl
  simpa only [hatom, smul_eq_mul, G, C] using h.2

-- The upper ray of a decreasing sequence is an initial segment of the ranks.
private theorem upper_ray_eq_range (v : ℕ → ℝ) (hv : Antitone v)
    (hd : Tendsto v atTop atBot) (b : ℝ) :
    {i | b < v i} = Iio ({i | b < v i}.ncard) := by
  obtain ⟨i, hi⟩ := tendsto_atTop_atBot.mp hd b
  have hex : ∃ i, v i ≤ b := ⟨i, hi i le_rfl⟩
  have he : {i | b < v i} = Iio (Nat.find hex) := by
    ext j
    exact ⟨fun hj => lt_of_not_ge fun hj' =>
      (not_le_of_gt hj) ((hv hj').trans (Nat.find_spec hex)),
      fun hj => lt_of_not_ge fun hj' => (not_le_of_gt hj) (Nat.find_min' hex hj')⟩
  rw [he, ncard_Iio_nat]

/-- The PGF of `detrended_ordered_clock_count_pgf` is the expectation of a
finite product over the actual upper ranks. The Fredholm terms use the
same step function as a product of column weights, with DV Eq. (3). -/
theorem detrended_ordered_clock_step_product (s : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (a : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2) - s ^ 2))))
    {r : ℕ} (u z : Fin (1 * r) → ℝ) (a : ℝ) (ha : ∀ j, a ≤ u j)
    (hz : ∀ j, 0 < z j) (hz₁ : ∀ j, z j ≤ 1) :
    let X := Fin 1 × ℝ
    let μ : Measure X := Measure.count.prod volume
    let W (x : ℝ) := ∏ j, if u j < x then z j else 1
    let F (v : ℕ → ℝ) := ∏ i ∈ Finset.range ({i | a < v i}.ncard), W (v i)
    let D (m : ℕ) (v : Fin m → X) :=
      (∏ j, (1 - W (v j).2)) *
        (Matrix.of fun i j => physicalAirySpectralKernel 0 (v i).2 (v j).2).det
    Integrable F (P : Measure _) ∧
      (∀ m, Integrable (D m) (Measure.pi fun _ => μ)) ∧
      (∫ v, F v ∂(P : Measure _)) =
        ∑' m : ℕ, (-1 : ℝ)^m / m.factorial * ∫ v, D m v ∂(Measure.pi fun _ => μ) := by
  classical
  intro X μ W F D
  obtain ⟨Q, hQ, _⟩ := existsUnique_detrended_ordered_clock_law s
  have hQP := detrended_clock_readout_unique s Q P hQ.2 hP
  have horder := hQP ▸ hQ.1
  -- Regroup the product over ranks by threshold and count the retained factors.
  have hF : F =ᵐ[(P : Measure (ℕ → ℝ))]
      fun v => ∏ j, z j ^ {i | u j < v i}.ncard := by
    filter_upwards [horder] with v hv
    dsimp only [F, W]
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro j _
    rw [← Finset.prod_filter, Finset.prod_const]
    congr 1
    have he : (Finset.range {i | a < v i}.ncard).filter (fun i => u j < v i) =
        Finset.range {i | u j < v i}.ncard := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · intro hi
        exact show i ∈ Iio {i | u j < v i}.ncard by
          rw [← upper_ray_eq_range v hv.1.antitone hv.2 (u j)]
          exact hi.2
      · intro hi
        have hu : u j < v i := by
          change i ∈ {i | u j < v i}
          rw [upper_ray_eq_range v hv.1.antitone hv.2 (u j)]
          exact hi
        refine ⟨?_, hu⟩
        change i ∈ Iio {i | a < v i}.ncard
        rw [← upper_ray_eq_range v hv.1.antitone hv.2 a]
        exact (ha j).trans_lt hu
    rw [he, Finset.card_range]
  have h := detrended_ordered_clock_count_pgf_integral s P hP u z hz hz₁
  -- Move the Fredholm column multipliers outside each determinant.
  have hD (m : ℕ) (v : Fin m → X) :
      (Matrix.of fun i j => physicalAirySpectralKernel 0 (v i).2 (v j).2 *
        (1 - ∏ k : Fin r, if u (finProdFinEquiv ((v j).1, k)) < (v j).2
          then z (finProdFinEquiv ((v j).1, k)) else 1)).det = D m v := by
    have hw (x : X) : (∏ k : Fin r, if u (finProdFinEquiv (x.1, k)) < x.2
        then z (finProdFinEquiv (x.1, k)) else 1) = W x.2 := by
      let e : Fin r ≃ Fin (1 * r) := (Equiv.uniqueProd (Fin r) (Fin 1)).symm.trans finProdFinEquiv
      apply Fintype.prod_equiv e
      intro j
      have hx : x.1 = 0 := Subsingleton.elim _ _
      rw [hx]
      rfl
    simp_rw [hw, mul_comm (physicalAirySpectralKernel 0 _ _)]
    exact Matrix.det_mul_row _ _
  refine ⟨h.1.congr hF.symm, ?_, ?_⟩
  · intro m
    exact (h.2.1 m).congr (ae_of_all _ (hD m))
  · rw [integral_congr_ae hF, h.2.2]
    simp_rw [hD]
    rfl

/-- The upper-rank product in `detrended_ordered_clock_step_product` admits
termwise integration of its finite subset expansion. The absolute majorant
uses `actual_clock_ray_exp_integrable` at the same law and lower threshold. -/
theorem detrended_ordered_clock_integral_degree_expansion (s : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (a : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2) - s ^ 2))))
    (a : ℝ) (w : ℝ → ℝ) (hw : Measurable w) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ x, |w x| ≤ M) (t : ℝ) :
    let R (v : ℕ → ℝ) := Finset.range {i | a < v i}.ncard
    let A (m : ℕ) (v : ℕ → ℝ) := ∑ S ∈ (R v).powersetCard m, ∏ i ∈ S, t * w (v i)
    let F (v : ℕ → ℝ) := ∏ i ∈ R v, (1 + t * w (v i))
    Integrable F (P : Measure _) ∧
      (∀ S, Integrable (A S) (P : Measure _)) ∧
      HasSum (fun S => ∫ v, A S v ∂(P : Measure _)) (∫ v, F v ∂(P : Measure _)) := by
  classical
  intro R A F
  let μ : Measure (ℕ → ℝ) := P
  let C (v : ℕ → ℝ) := {i | a < v i}.ncard
  have hC : Measurable C :=
    measurable_ncard.comp (measurable_set_iff.mpr fun i =>
      measurableSet_setOfPred.mp (measurableSet_lt measurable_const (measurable_pi_apply i)))
  have hA (m : ℕ) : Measurable (A m) := by
    intro T hT
    let g (k : ℕ) (v : ℕ → ℝ) :=
      ∑ S ∈ (Finset.range k).powersetCard m, ∏ i ∈ S, t * w (v i)
    have hg (k : ℕ) : Measurable (g k) :=
      Finset.measurable_sum _ fun S _ =>
        Finset.measurable_prod _ fun i _ => (hw.comp (measurable_pi_apply i)).const_mul t
    have he : A m ⁻¹' T = ⋃ k : ℕ, C ⁻¹' {k} ∩ g k ⁻¹' T := by
      ext v
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
      constructor
      · exact fun hv => ⟨C v, rfl, hv⟩
      · rintro ⟨k, hk, hv⟩
        subst k
        exact hv
    rw [he]
    exact MeasurableSet.iUnion fun k => (hC (measurableSet_singleton k)).inter (hg k hT)
  let E (v : ℕ → ℝ) := Real.exp ((|t| * M) * (C v : ℝ))
  have hE : Integrable E μ :=
    actual_clock_ray_exp_integrable s P hP a (|t| * M) (mul_nonneg (abs_nonneg _) hM)
  let B (m : ℕ) (v : ℕ → ℝ) :=
    ∑ S ∈ (R v).powersetCard m, ∏ i ∈ S, |t * w (v i)|
  -- Group the finite expansion by degree and dominate each coefficient by its absolute sum.
  have hsupport (v : ℕ → ℝ) (m : ℕ) (hm : m ∉ Finset.range ((R v).card + 1)) :
      (R v).powersetCard m = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simpa only [Finset.mem_range, Nat.lt_succ_iff,
      not_le] using hm)
  have hsum (v : ℕ → ℝ) : HasSum (fun m => A m v) (F v) := by
    rw [show F v = ∑ m ∈ Finset.range ((R v).card + 1), A m v by
      dsimp only [F, A]
      rw [Finset.prod_one_add, Finset.sum_powerset]]
    exact hasSum_sum_of_ne_finset_zero fun m hm => by simp only [A, hsupport v m hm,
      Finset.sum_empty]
  have hnorm (v : ℕ → ℝ) : HasSum (fun m => B m v) (∏ i ∈ R v, (1 + |t * w (v i)|)) := by
    rw [Finset.prod_one_add, Finset.sum_powerset]
    exact hasSum_sum_of_ne_finset_zero fun m hm => by simp only [B, hsupport v m hm,
      Finset.sum_empty]
  have hAB (m : ℕ) (v : ℕ → ℝ) : ‖A m v‖ ≤ B m v := by
    dsimp only [A, B]
    simpa only [norm_prod, Real.norm_eq_abs] using
      (norm_sum_le (s := (R v).powersetCard m) fun S => ∏ i ∈ S, t * w (v i))
  have habs (v : ℕ → ℝ) : Summable (fun m => ‖A m v‖) :=
    (hnorm v).summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => hAB m v)
  -- The product of absolute factors is at most the exponential of the count.
  have hmajor (v : ℕ → ℝ) : (∑' S, ‖A S v‖) ≤ E v := by
    refine (habs v).tsum_le_tsum (fun m => hAB m v) (hnorm v).summable |>.trans ?_
    rw [(hnorm v).tsum_eq]
    calc
      _ ≤ ∏ _ ∈ R v, Real.exp (|t| * M) := by
        apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
        intro i _
        have hi : |t * w (v i)| ≤ |t| * M := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hbound (v i)) (abs_nonneg t)
        linarith only [hi, Real.add_one_le_exp (|t| * M)]
      _ = E v := by
        rw [Finset.prod_const, ← Real.exp_natCast_mul]
        simp only [R, Finset.card_range, E, C, mul_comm]
  have hsumMeas : AEStronglyMeasurable (fun v => ∑' S, ‖A S v‖) μ := by
    exact (Measurable.tsum fun S => (hA S).norm).aestronglyMeasurable
  have hsumInt : Integrable (fun v => ∑' S, ‖A S v‖) μ := by
    refine hE.mono' hsumMeas (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
    exact hmajor v
  have hAi (S : ℕ) : Integrable (A S) μ :=
    hE.mono' (hA S).aestronglyMeasurable (ae_of_all _ fun v =>
      ((habs v).le_tsum S (fun _ _ => norm_nonneg _)).trans (hmajor v))
  have hFi : Integrable F μ := by
    have he : F = fun v => ∑' S, A S v := funext fun v => (hsum v).tsum_eq.symm
    refine hE.mono' (he ▸ (Measurable.tsum hA).aestronglyMeasurable) (ae_of_all _ fun v => ?_)
    rw [congrFun he v]
    exact (norm_tsum_le_tsum_norm (habs v)).trans (hmajor v)
  exact ⟨hFi, hAi, hasSum_integral_of_dominated_convergence (fun S v => ‖A S v‖)
    (fun S => (hA S).aestronglyMeasurable) (fun _ => ae_of_all _ fun _ => le_rfl)
    (ae_of_all _ habs) hsumInt (ae_of_all _ hsum)⟩

private theorem real_series_coeff_eq (c d : ℕ → ℝ)
    (hc : Summable (fun m => |c m|)) (hd : Summable (fun m => |d m|))
    (he : ∃ᶠ t in 𝓝[≠] (0 : ℝ), (∑' m, c m * t ^ m) = ∑' m, d m * t ^ m) :
    c = d := by
  let C := FormalMultilinearSeries.ofScalars ℝ c
  let D := FormalMultilinearSeries.ofScalars ℝ d
  have hC : 0 < C.radius := by
    refine zero_lt_one.trans_le ?_
    apply FormalMultilinearSeries.le_radius_of_summable_norm (r := 1)
    simpa [C, Real.norm_eq_abs] using hc
  have hD : 0 < D.radius := by
    refine zero_lt_one.trans_le ?_
    apply FormalMultilinearSeries.le_radius_of_summable_norm (r := 1)
    simpa [D, Real.norm_eq_abs] using hd
  have hC' := (C.hasFPowerSeriesOnBall hC).hasFPowerSeriesAt
  have hD' := (D.hasFPowerSeriesOnBall hD).hasFPowerSeriesAt
  have hef : ∃ᶠ t in 𝓝[≠] (0 : ℝ), C.sum t = D.sum t := by
    change ∃ᶠ t in 𝓝[≠] (0 : ℝ),
      FormalMultilinearSeries.ofScalarsSum c t = FormalMultilinearSeries.ofScalarsSum d t
    simpa only [FormalMultilinearSeries.ofScalars_sum_eq, smul_eq_mul] using he
  have hEq := hC'.eq_formalMultilinearSeries_of_eventually hD'
    ((hC'.analyticAt.frequently_eq_iff_eventually_eq hD'.analyticAt).mp hef)
  funext m
  have h := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ => p m (fun _ => 1)) hEq
  simpa only [C, D, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul,
    mul_one] using h

/-- Coefficient extraction for a bounded ray weight whose radial step product
is supplied by `detrended_ordered_clock_step_product` near zero. The
integrated subset expansion and `actual_clock_weighted_ray_determinants_summable`
give converging scalar series on both sides. -/
theorem detrended_ordered_clock_step_coefficients (s : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (a : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2) - s ^ 2))))
    {r : ℕ} (u : Fin (1 * r) → ℝ) (a : ℝ) (ha : ∀ j, a ≤ u j)
    (w : ℝ → ℝ) (hw : Measurable w) (M : ℝ) (hM : 0 < M)
    (hb : ∀ x, |w x| ≤ M) (hzero : ∀ x ≤ a, w x = 0)
    (hstep : ∃ᶠ t in 𝓝[≠] (0 : ℝ), ∃ z : Fin (1 * r) → ℝ,
      (∀ j, 0 < z j) ∧ (∀ j, z j ≤ 1) ∧
      ∀ x, (∏ j, if u j < x then z j else 1) = 1 + t * w x) (m : ℕ) :
    let X := Fin 1 × ℝ
    let μ : Measure X := Measure.count.prod (volume.restrict (Ioi a))
    let A (v : ℕ → ℝ) :=
      ∑ S ∈ (Finset.range {i | a < v i}.ncard).powersetCard m, ∏ i ∈ S, w (v i)
    let D (v : Fin m → X) :=
      (∏ j, w (v j).2) *
        (Matrix.of fun i j => physicalAirySpectralKernel 0 (v i).2 (v j).2).det
    Integrable A (P : Measure _) ∧ Integrable D (Measure.pi fun _ => μ) ∧
      (∫ v, A v ∂(P : Measure _)) = (m.factorial : ℝ)⁻¹ * ∫ v, D v ∂(Measure.pi fun _ => μ) := by
  classical
  intro X μ A D
  let ν : Measure X := Measure.count.prod volume
  let R (v : ℕ → ℝ) := Finset.range {i | a < v i}.ncard
  let A' (m : ℕ) (v : ℕ → ℝ) := ∑ S ∈ (R v).powersetCard m, ∏ i ∈ S, w (v i)
  let D' (m : ℕ) (v : Fin m → X) :=
    (∏ j, w (v j).2) *
      (Matrix.of fun i j => physicalAirySpectralKernel 0 (v i).2 (v j).2).det
  let c (m : ℕ) := ∫ v, A' m v ∂(P : Measure _)
  let d (m : ℕ) := (m.factorial : ℝ)⁻¹ * ∫ v, D' m v ∂(Measure.pi fun _ => μ)
  have hD := actual_clock_weighted_ray_determinants_summable a M 1 hM zero_lt_one w hw hb
  have hed (k : ℕ) : |d k| =
      (1 : ℝ)^k * |(-1 : ℝ)^k / k.factorial * ∫ v, D' k v ∂(Measure.pi fun _ => μ)| := by
    simp only [d, one_pow, one_mul, abs_mul, div_eq_mul_inv, abs_pow, abs_neg, abs_one]
  have hd : Summable (fun k => |d k|) := by simpa only [hed] using hD.2
  have hleft (t : ℝ) : HasSum (fun k => c k * t^k)
      (∫ v, ∏ i ∈ R v, (1 + t * w (v i)) ∂(P : Measure _)) := by
    have h := (detrended_ordered_clock_integral_degree_expansion s P hP a w hw M hM.le hb t).2.2
    have he (k : ℕ) (v : ℕ → ℝ) :
        (∑ S ∈ (R v).powersetCard k, ∏ i ∈ S, t * w (v i)) = t^k * A' k v := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun S hS => by
        rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hS).2]
    simpa only [R, he, integral_const_mul, c, mul_comm] using h
  have hc : Summable (fun k => |c k|) := by
    simpa only [Real.norm_eq_abs, one_pow, mul_one] using (hleft 1).summable.norm
  have hrestrict (k : ℕ) :
      (∫ v, D' k v ∂(Measure.pi fun _ => ν)) =
        ∫ v, D' k v ∂(Measure.pi fun _ => μ) := by
    let S : Set X := univ ×ˢ Ioi a
    let T : Set (Fin k → X) := univ.pi fun _ => S
    have hT : MeasurableSet T := MeasurableSet.univ_pi fun _ =>
      MeasurableSet.univ.prod measurableSet_Ioi
    have hν : ν.restrict S = μ := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    have hμ : (Measure.pi fun _ : Fin k => ν).restrict T = Measure.pi fun _ => μ := by
      rw [Measure.restrict_pi_pi]
      simp only [hν]
    have hi : T.indicator (D' k) = D' k := by
      funext v
      refine Set.indicator_apply_eq_self.mpr fun hv => ?_
      have hbad : ∃ j, (v j).2 ≤ a := by
        by_contra! hbad
        apply hv
        exact Set.mem_univ_pi.mpr fun j => ⟨Set.mem_univ _, hbad j⟩
      obtain ⟨j, hj⟩ := hbad
      dsimp only [D']
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (hzero _ hj), zero_mul]
    rw [← hμ, ← integral_indicator hT, hi]
  have heq : ∃ᶠ t in 𝓝[≠] (0 : ℝ), (∑' k, c k * t^k) = ∑' k, d k * t^k := by
    apply hstep.mono
    rintro t ⟨z, hz, hz₁, hW⟩
    have h := (detrended_ordered_clock_step_product s P hP u z a ha hz hz₁).2.2
    simp_rw [hW] at h
    rw [(hleft t).tsum_eq, h]
    apply tsum_congr
    intro k
    have hprod (v : Fin k → X) :
        (∏ j, (1 - (1 + t * w (v j).2))) *
          (Matrix.of fun i j => physicalAirySpectralKernel 0 (v i).2 (v j).2).det =
          (-t)^k * D' k v := by
      simp_rw [show ∀ x : ℝ, 1 - (1 + t*x) = (-t)*x by intro x; ring]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_assoc _ _ _
    have hInt := congrArg (fun f : (Fin k → X) → ℝ => ∫ v, f v ∂(Measure.pi fun _ => ν))
      (funext hprod)
    change (-1 : ℝ)^k / k.factorial * (∫ v : Fin k → X,
      (∏ j, (1 - (1 + t * w (v j).2))) *
        (Matrix.of fun i j => physicalAirySpectralKernel 0 (v i).2 (v j).2).det
        ∂(Measure.pi fun _ => ν)) = d k * t^k
    rw [hInt, integral_const_mul, hrestrict, neg_pow]
    change _ = (k.factorial : ℝ)⁻¹ * (∫ v, D' k v ∂(Measure.pi fun _ : Fin k => μ)) * t^k
    have hsign : (-1 : ℝ)^k * (-1)^k = 1 := by rw [← mul_pow]; simp
    calc
      _ = ((-1 : ℝ)^k * (-1)^k) * ((k.factorial : ℝ)⁻¹ *
          ∫ v, D' k v ∂(Measure.pi fun _ : Fin k => μ)) * t^k := by ring
      _ = _ := by rw [hsign, one_mul]
  have hcoeff := congrFun (real_series_coeff_eq c d hc hd heq) m
  have hA := (detrended_ordered_clock_integral_degree_expansion s P hP a w hw M hM.le hb 1).2.1 m
  simp only [one_mul] at hA
  exact ⟨hA, hD.1 m, hcoeff⟩

-- The successive PGF factors are ratios of neighboring positive step levels.
private theorem frequently_step_ratios {n : ℕ} (u b : Fin n → ℝ)
    (hu : Monotone u) (hb : ∀ j, 0 ≤ b j) :
    ∃ᶠ t in 𝓝[≠] (0 : ℝ), ∃ z : Fin n → ℝ,
      (∀ j, 0 < z j) ∧ (∀ j, z j ≤ 1) ∧
      ∀ x, (∏ j, if u j < x then z j else 1) =
        1 + t * ∑ j, if u j < x then b j else 0 := by
  classical
  let B (k : ℕ) := if hk : k < n then b ⟨k, hk⟩ else 0
  let U (x : ℝ) (k : ℕ) := if hk : k < n then u ⟨k, hk⟩ < x else False
  let S (k : ℕ) := ∑ i ∈ Finset.range k, B i
  have hB (k : ℕ) : 0 ≤ B k := by
    dsimp only [B]
    split_ifs with hk
    · exact hb _
    · exact le_rfl
  let L := S n + 1
  have hL : 0 < L := lt_of_le_of_lt (Finset.sum_nonneg fun i _ => hB i) (lt_add_one _)
  have hn : ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ Ioo (-1 / L) 0 :=
    Ioo_mem_nhdsLT (div_neg_of_neg_of_pos (by norm_num) hL)
  apply (hn.frequently).filter_mono (nhdsLT_le_nhdsNE 0) |>.mono
  intro t ht
  let f (k : ℕ) := 1 + t * S k
  have hf (k : ℕ) (hk : k ≤ n) : 0 < f k := by
    have hS : S k ≤ S n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun i _ _ => hB i
    have hmul : -1 < t * L := by
      have ht' := (div_lt_iff₀ hL).mp ht.1
      exact ht'
    have hle : t * L ≤ t * S k :=
      mul_le_mul_of_nonpos_left (hS.trans (le_add_of_nonneg_right zero_le_one)) ht.2.le
    dsimp only [f]
    linarith only [hmul.trans_le hle]
  have hfs (k : ℕ) : f (k + 1) ≤ f k := by
    dsimp only [f, S]
    rw [Finset.sum_range_succ, mul_add, ← add_assoc]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg ht.2.le (hB k))
  refine ⟨fun j => f (j.val + 1) / f j.val,
    fun j => div_pos (hf _ j.isLt) (hf _ j.isLt.le),
    fun j => (div_le_one (hf _ j.isLt.le)).mpr (hfs j.val), ?_⟩
  intro x
  have hp (k : ℕ) (hk : k ≤ n) :
      (∏ i ∈ Finset.range k, if U x i then f (i + 1) / f i else 1) =
        1 + t * ∑ i ∈ Finset.range k, if U x i then B i else 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ, ih (Nat.le_of_succ_le hk)]
      by_cases hUk : U x k
      · have hk' : k < n := hk
        have hprior (i : ℕ) (hi : i ∈ Finset.range k) : U x i := by
          have hil := Finset.mem_range.mp hi
          have hin := hil.trans hk'
          have hux : u ⟨k, hk'⟩ < x := by simpa only [U, dite_eq_left hk'] using hUk
          simpa only [U, dite_eq_left hin] using (hu (show (⟨i, hin⟩ : Fin n) ≤ ⟨k, hk'⟩ from
            hil.le)).trans_lt hux
        have hs : (∑ i ∈ Finset.range k, if U x i then B i else 0) = S k :=
          Finset.sum_congr rfl fun i hi => ite_eq_left (hprior i hi)
        rw [ite_eq_left hUk, ite_eq_left hUk, hs]
        change f k * (f (k + 1) / f k) = _
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ (hf _ (Nat.le_of_succ_le hk)).ne']
        simp only [f, S, Finset.sum_range_succ]
      · rw [ite_eq_right hUk, ite_eq_right hUk, mul_one, add_zero]
  simpa only [← Fin.prod_univ_eq_prod_range, ← Fin.sum_univ_eq_sum_range, U, B,
    dite_eq_left (Fin.isLt _)] using hp n le_rfl

/-- Nonnegative linear combinations of ordered strict upper rays in
`detrended_ordered_clock_count_pgf` give the corresponding factorial
coefficients on the actual rank law. The determinant is DV Eq. (3). -/
theorem detrended_ordered_clock_upper_step_factorial (s : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (a : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2) - s ^ 2))))
    {r : ℕ} (u b : Fin (1 * r) → ℝ) (hu : Monotone u) (hb : ∀ j, 0 ≤ b j)
    (a : ℝ) (ha : ∀ j, a ≤ u j) (m : ℕ) :
    let X := Fin 1 × ℝ
    let μ : Measure X := Measure.count.prod (volume.restrict (Ioi a))
    let w (x : ℝ) := ∑ j, if u j < x then b j else 0
    let A (v : ℕ → ℝ) :=
      ∑ S ∈ (Finset.range {i | a < v i}.ncard).powersetCard m, ∏ i ∈ S, w (v i)
    let D (v : Fin m → X) :=
      (∏ j, w (v j).2) *
        (Matrix.of fun i j => physicalAirySpectralKernel 0 (v i).2 (v j).2).det
    Integrable A (P : Measure _) ∧ Integrable D (Measure.pi fun _ => μ) ∧
      (∫ v, A v ∂(P : Measure _)) = (m.factorial : ℝ)⁻¹ * ∫ v, D v ∂(Measure.pi fun _ => μ) := by
  classical
  intro X μ w A D
  let M := 1 + ∑ j, b j
  have hM : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun j _ => hb j)
  have hw : Measurable w :=
    Finset.measurable_sum _ fun j _ => Measurable.ite (measurableSet_Ioi (a := u j))
      measurable_const measurable_const
  have hbound (x : ℝ) : |w x| ≤ M := by
    have hw₀ : 0 ≤ w x := Finset.sum_nonneg fun j _ => by split_ifs <;> simp [hb]
    rw [abs_of_nonneg hw₀]
    refine (Finset.sum_le_sum fun j _ => ?_).trans (le_add_of_nonneg_left zero_le_one)
    split_ifs
    · exact le_rfl
    · exact hb j
  have hzero (x : ℝ) (hx : x ≤ a) : w x = 0 :=
    Finset.sum_eq_zero fun j _ => ite_eq_right (not_lt_of_ge (hx.trans (ha j)))
  exact detrended_ordered_clock_step_coefficients s P hP u a ha w hw M hM hbound hzero
    (frequently_step_ratios u b hu hb) m

-- Each m-element subset has exactly m! enumerations by injective tuples.
private theorem sum_rank_embeddings (R : Finset ℕ) (m : ℕ) (g : ℕ → ℝ) :
    (∑ e : Fin m ↪ R, ∏ i, g (e i)) =
      (m.factorial : ℝ) * ∑ S ∈ R.powersetCard m, ∏ i ∈ S, g i := by
  classical
  let im (e : Fin m ↪ R) : R.powersetCard m :=
    ⟨Finset.univ.map (e.trans (Function.Embedding.subtype _)), Finset.mem_powersetCard.mpr
      ⟨by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
        exact (e i).property,
        by simp⟩⟩
  rw [← Fintype.sum_fiberwise im, Finset.mul_sum, ← Finset.sum_attach (s := R.powersetCard m),
    Finset.univ_eq_attach]
  apply Finset.sum_congr rfl
  intro S _
  let equiv : {e // im e = S} ≃ (Fin m ≃ S.val) := by
    refine
      { toFun := fun e => Equiv.ofBijective (fun i => ⟨(e.val i).val, ?_⟩) ⟨?_, ?_⟩
        invFun := fun f => ⟨⟨fun i => ⟨(f i).val,
          (Finset.mem_powersetCard.mp S.property).1 (f i).property⟩, ?_⟩, ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · have he := congrArg (fun S : R.powersetCard m => S.val) e.property
      exact he ▸ Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
    · intro i j h
      exact e.val.injective (Subtype.ext (congrArg (fun y : S.val => y.val) h))
    · intro x
      have he := congrArg (fun S : R.powersetCard m => S.val) e.property
      have hx : x.val ∈ (im e.val).val := he.symm ▸ x.property
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hx
      exact ⟨i, Subtype.ext hi⟩
    · intro i j h
      exact f.injective (Subtype.ext (congrArg (fun y : R => y.val) h))
    · apply Subtype.ext
      ext x
      constructor
      · intro hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
        exact (f i).property
      · intro hx
        obtain ⟨i, hi⟩ := f.surjective ⟨x, hx⟩
        exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩
    · intro e
      exact Subtype.ext (Function.Embedding.ext fun _ => rfl)
    · intro f
      exact Equiv.ext fun _ => rfl
  have hprod (e : {e // im e = S}) : (∏ i, g (e.val i)) = ∏ x : S.val, g x :=
    Fintype.prod_equiv (equiv e) _ _ fun _ => rfl
  rw [Fintype.sum_equiv equiv _ (fun _ => ∏ i : S.val, g i) hprod]
  let e₀ : S.val ≃ Fin m := Fintype.equivFinOfCardEq
    (by simpa using (Finset.mem_powersetCard.mp S.property).2)
  have hcard : Fintype.card (Fin m ≃ S.val) = m.factorial := by
    rw [Fintype.card_equiv e₀.symm, Fintype.card_fin]
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  simp only [Finset.prod_attach, Finset.univ_eq_attach]

/-- The coefficient identity `detrended_ordered_clock_upper_step_factorial`
in its ordered injective-tuple form for the same step test in every coordinate. -/
theorem detrended_ordered_clock_upper_step_injective (s : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (a : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2) - s ^ 2))))
    {r : ℕ} (u b : Fin (1 * r) → ℝ) (hu : Monotone u) (hb : ∀ j, 0 ≤ b j)
    (a : ℝ) (ha : ∀ j, a ≤ u j) (m : ℕ) :
    let X := Fin 1 × ℝ
    let μ : Measure X := Measure.count.prod (volume.restrict (Ioi a))
    let w (x : ℝ) := ∑ j, if u j < x then b j else 0
    let A (v : ℕ → ℝ) :=
      ∑ e : Fin m ↪ Finset.range {i | a < v i}.ncard, ∏ i, w (v (e i))
    let D (v : Fin m → X) :=
      (∏ j, w (v j).2) *
        (Matrix.of fun i j => physicalAirySpectralKernel 0 (v i).2 (v j).2).det
    Integrable A (P : Measure _) ∧ Integrable D (Measure.pi fun _ => μ) ∧
      (∫ v, A v ∂(P : Measure _)) = ∫ v, D v ∂(Measure.pi fun _ => μ) := by
  classical
  intro X μ w A D
  have h := detrended_ordered_clock_upper_step_factorial s P hP u b hu hb a ha m
  have hA : A = fun v => (m.factorial : ℝ) *
      ∑ S ∈ (Finset.range {i | a < v i}.ncard).powersetCard m, ∏ i ∈ S, w (v i) :=
    funext fun v => sum_rank_embeddings _ m (w ∘ v)
  rw [hA]
  refine ⟨h.1.const_mul _, h.2.1, ?_⟩
  rw [integral_const_mul]
  change _ * (∫ v : ℕ → ℝ, ∑ S ∈ (Finset.range {i | a < v i}.ncard).powersetCard m,
    ∏ i ∈ S, w (v i) ∂(P : Measure _)) = _
  rw [h.2.2, ← mul_assoc, mul_inv_cancel₀ (by positivity : (m.factorial : ℝ) ≠ 0), one_mul]

end PathLaws.DL
