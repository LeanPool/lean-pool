/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.Order.Interval.Set.Nat
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryCountMomentTransfer
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVRigidityCountScales
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryCountBernstein

/-! # DV airy count rigidity -/

@[expose] public section
open Filter MeasureTheory Set
open ProbabilityTheory
open scoped Topology
namespace PathLaws.DL

/-- The actual strict-ray count has the uniform bounded mean error of
Dauvergne–Virág Lemma 5.1(i). This follows from the exact mean identity
`detrended_clock_ray_count_moments` and `physical_airy_integral_diagonal_error`. -/
theorem detrended_clock_ray_count_mean_error :
    ∃ C : ℝ, 0 < C ∧ ∀ (s a : ℝ) (P : ProbabilityMeasure (ℕ → ℝ)),
      (∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
        Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
          (𝓝 (P.map (fun z (i : Fin (1 * r)) =>
            z (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) - s ^ 2)))) →
      Integrable (fun v : ℕ → ℝ => ({i | -a < v i}.ncard : ℝ)) (P : Measure _) ∧
      |(∫ v : ℕ → ℝ, ({i | -a < v i}.ncard : ℝ) ∂(P : Measure _)) -
        (max a 0 / (3 * Real.pi / 2) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2)| ≤ C := by
  obtain ⟨C, hC, hdiag⟩ := physical_airy_integral_diagonal_error
  refine ⟨C, hC, ?_⟩
  intro s a P hP
  -- Substitute the actual count's exact diagonal-integral mean.
  have hm := detrended_clock_ray_count_moments s a P hP
  refine ⟨hm.1, ?_⟩
  rw [hm.2.2.2.2.2.1]
  exact (hdiag a).2

/-- The actual count variance is at most its mean, by the projection
decomposition `physical_airy_off_diagonal_square` and the moment identities
`detrended_clock_ray_count_moments` (Dauvergne–Virág Lemma 5.1(ii)). -/
theorem detrended_clock_ray_variance_le_mean (s a : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (i : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) - s ^ 2)))) :
    Var[(fun v : ℕ → ℝ => ({i | -a < v i}.ncard : ℝ)); (P : Measure _)] ≤
      ∫ v : ℕ → ℝ, ({i | -a < v i}.ncard : ℝ) ∂(P : Measure _) := by
  have hm := detrended_clock_ray_count_moments s a P hP
  have hd := physical_airy_off_diagonal_square a
  -- The squared-kernel integral subtracted from the trace is nonnegative.
  have hn : 0 ≤ ∫ p in Ici (-a) ×ˢ Ici (-a),
      physicalAirySpectralKernel 0 p.1 p.2 ^ 2 ∂(volume.prod volume) :=
    integral_nonneg fun _ => sq_nonneg _
  rw [hm.2.2.2.2.2.2, hm.2.2.2.2.2.1]
  linarith [hd.2.2]

/-- Below cutoff one, the actual count variance is uniformly bounded by the
diagonal trace at one, using `detrended_clock_ray_variance_le_mean` and
`detrended_clock_ray_count_moments` (DV Lemma 5.1(ii)). -/
theorem detrended_clock_ray_variance_small_cutoff (s a : ℝ) (ha : a ≤ 1)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (i : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) - s ^ 2)))) :
    Var[(fun v : ℕ → ℝ => ({i | -a < v i}.ncard : ℝ)); (P : Measure _)] ≤
      ∫ x in Ici (-1 : ℝ), physicalAirySpectralKernel 0 x x := by
  -- The diagonal kernel is nonnegative, so its trace grows with the ray.
  have hn (x : ℝ) : 0 ≤ physicalAirySpectralKernel 0 x x := by
    simp only [physicalAirySpectralKernel, lt_self_iff_false, ite_false, zero_mul,
      Real.exp_zero, one_mul, ← pow_two]
    exact integral_nonneg fun _ => sq_nonneg _
  have hsubset : Ici (-a) ⊆ Ici (-1 : ℝ) := Ici_subset_Ici.mpr (by linarith)
  have htrace := setIntegral_mono_set (physical_airy_integral_diagonal_eq 1).1
    (ae_of_all _ hn) hsubset.eventuallySubset
  -- The variance is bounded by the mean, which equals the diagonal trace.
  calc
    _ ≤ ∫ v : ℕ → ℝ, ({i | -a < v i}.ncard : ℝ) ∂(P : Measure _) :=
      detrended_clock_ray_variance_le_mean s a P hP
    _ = ∫ x in Ici (-a), physicalAirySpectralKernel 0 x x :=
      (detrended_clock_ray_count_moments s a P hP).2.2.2.2.2.1
    _ ≤ _ := htrace

/-- The actual strict-ray count satisfies Dauvergne–Virág Lemma 5.2.
The centered Bernstein bound `detrended_clock_ray_count_bernstein` uses the
finite Hermite derivation of its moment-generating function input. The mean
and variance estimates of Lemma 5.1 give the stated center and rate. -/
theorem detrended_clock_ray_count_concentration :
    ∃ α c : ℝ, 0 < α ∧ 0 < c ∧
      ∀ (s a b : ℝ) (P : ProbabilityMeasure (ℕ → ℝ)),
        (∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
          Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
            (𝓝 (P.map (fun z (i : Fin (1 * r)) =>
              z (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) - s ^ 2)))) →
        α * Real.log (max a 2) < b →
        (P : Measure (ℕ → ℝ)).real {v |
          b ≤ |({i | -a < v i}.ncard : ℝ) -
             (max a 0 / (3 * Real.pi / 2) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2)|} ≤
          c * Real.exp (-b) := by
  obtain ⟨H, hH, hmean⟩ := detrended_clock_ray_count_mean_error
  obtain ⟨A₁, A₂, hA₁, hA₂, hlarge⟩ := detrended_clock_ray_count_variance_log_bound
  let J := ∫ x in Ici (-1 : ℝ), physicalAirySpectralKernel 0 x x
  have hJ : 0 ≤ J := integral_nonneg fun x => by
    simp only [physicalAirySpectralKernel, lt_self_iff_false, ite_false, zero_mul,
      Real.exp_zero, one_mul, ← pow_two]
    exact integral_nonneg fun _ => sq_nonneg _
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let A := A₁ + (A₂ + J) / Real.log 2
  have hA : 0 < A := by dsimp [A]; positivity
  let α := max (10 * H / Real.log 2) (20 * A)
  have hα : 0 < α := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨α, 2, hα, by norm_num, ?_⟩
  intro s a b P hP hb
  let μ : Measure (ℕ → ℝ) := P
  let count (x : ℝ) (v : ℕ → ℝ) : ℝ := ({i | -x < v i}.ncard : ℝ)
  let κ := (3 * Real.pi / 2) ^ ((2 : ℝ) / 3)
  let center (x : ℝ) := (max x 0 / κ) ^ ((3 : ℝ) / 2)
  change μ.real {v | b ≤ |count a v - center a|} ≤ 2 * Real.exp (-b)
  -- Prove the Bernstein estimate with the source center at nonnegative cutoffs.
  have hnonneg (x : ℝ) (hx : 0 ≤ x) (hb : α * Real.log (max x 2) < b) :
      μ.real {v | b ≤ |count x v - (x / κ) ^ ((3 : ℝ) / 2)|} ≤ 2 * Real.exp (-b) := by
    let V := Var[count x; μ]
    let mean := ∫ v, count x v ∂μ
    have hlog2max : Real.log 2 ≤ Real.log (max x 2) :=
      Real.log_le_log (by norm_num) (le_max_right x 2)
    have hlogmax : 0 < Real.log (max x 2) := hlog2.trans_le hlog2max
    have hbpos : 0 < b := (mul_pos hα hlogmax).trans hb
    -- Bound the variance by A times the logarithm, including small cutoffs.
    have hconst : A₂ + J ≤ (A₂ + J) / Real.log 2 * Real.log (max x 2) := by
      calc
        _ = (A₂ + J) / Real.log 2 * Real.log 2 :=
          (div_mul_cancel₀ _ (ne_of_gt hlog2)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog2max (by positivity)
    have hV : V ≤ A * Real.log (max x 2) := by
      have hfirst : 0 ≤ A₁ * Real.log (max x 2) := mul_nonneg hA₁.le hlogmax.le
      have hsplit : A * Real.log (max x 2) =
          A₁ * Real.log (max x 2) + (A₂ + J) / Real.log 2 * Real.log (max x 2) := by
        rw [add_mul]
      rw [hsplit]
      by_cases hxlarge : 1 ≤ x
      · have hlogx := Real.log_le_log (by positivity : 0 < x) (le_max_left x 2)
        exact (hlarge s x hxlarge P hP).trans (add_le_add
          (mul_le_mul_of_nonneg_left hlogx hA₁.le) (by linarith only [hconst, hJ]))
      · exact (detrended_clock_ray_variance_small_cutoff s x (le_of_not_ge hxlarge) P hP).trans
          (by linarith only [hconst, hA₂, hfirst])
    -- Absorb the mean error and variance into the logarithmic threshold.
    have hHthreshold : 10 * H ≤ b := by
      calc
        _ = 10 * H / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ (ne_of_gt hlog2)).symm
        _ ≤ (10 * H / Real.log 2) * Real.log (max x 2) :=
          mul_le_mul_of_nonneg_left hlog2max (by positivity)
        _ ≤ α * Real.log (max x 2) := mul_le_mul_of_nonneg_right (le_max_left _ _) hlogmax.le
        _ ≤ b := hb.le
    have hHcap : H ≤ b / 10 := by linarith only [hHthreshold]
    have hVcap : V ≤ b / 20 := by
      have hscaled : 20 * V ≤ b := calc
        _ ≤ 20 * (A * Real.log (max x 2)) := mul_le_mul_of_nonneg_left hV (by norm_num)
        _ = (20 * A) * Real.log (max x 2) := by rw [mul_assoc]
        _ ≤ α * Real.log (max x 2) := mul_le_mul_of_nonneg_right (le_max_right _ _) hlogmax.le
        _ ≤ b := hb.le
      linarith only [hscaled]
    let u := b - H
    have hulower : 9 / 10 * b ≤ u := by dsimp [u]; linarith only [hHcap]
    have huupper : u ≤ b := sub_le_self _ hH.le
    have hu : 0 < u := (mul_pos (by norm_num) hbpos).trans_le hulower
    -- The triangle inequality gives inclusion of the nonstrict deviation events.
    have herror : |mean - (x / κ) ^ ((3 : ℝ) / 2)| ≤ H := by
      simpa only [max_eq_left hx] using (hmean s x P hP).2
    have hsubset : {v | b ≤ |count x v - (x / κ) ^ ((3 : ℝ) / 2)|} ⊆
        {v | u ≤ |count x v - mean|} := by
      intro v hv
      change b ≤ |count x v - (x / κ) ^ ((3 : ℝ) / 2)| at hv
      have htriangle : |count x v - (x / κ) ^ ((3 : ℝ) / 2)| ≤ |count x v - mean| + H := by
        calc
          _ = |(count x v - mean) + (mean - (x / κ) ^ ((3 : ℝ) / 2))| := by
            apply congrArg abs
            ring
          _ ≤ |count x v - mean| + |mean - (x / κ) ^ ((3 : ℝ) / 2)| := abs_add_le _ _
          _ ≤ _ := add_le_add_right herror _
      change b - H ≤ |count x v - mean|
      linarith only [hv, htriangle]
    -- At deviation u the centered Bernstein exponent is at most -b.
    have hVnonneg : 0 ≤ V := variance_nonneg (count x) μ
    have hden : 0 < 2 * (V + u / 3) := by positivity
    have hdenbound : 2 * (V + u / 3) < ((9 / 10 : ℝ) ^ 2) * b := by
      calc
        _ ≤ (1 / 10 + 2 / 3) * b := by linarith only [hVcap, huupper]
        _ < _ := mul_lt_mul_of_pos_right (by norm_num) hbpos
    have hexponent : -(u ^ 2) / (2 * (V + u / 3)) ≤ -b := by
      rw [neg_div]
      apply neg_le_neg
      apply (le_div_iff₀ hden).2
      calc
        _ ≤ b * (((9 / 10 : ℝ) ^ 2) * b) := mul_le_mul_of_nonneg_left hdenbound.le hbpos.le
        _ = (9 / 10 * b) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hulower 2
    calc
      _ ≤ μ.real {v | u ≤ |count x v - mean|} :=
        measureReal_mono hsubset (measure_ne_top μ _)
      _ ≤ 2 * Real.exp (-(u ^ 2) / (2 * (V + u / 3))) :=
        detrended_clock_ray_count_bernstein s x u hu P hP
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) (by norm_num)
  by_cases ha : 0 ≤ a
  · simpa only [center, max_eq_left ha] using hnonneg a ha hb
  · -- At negative cutoffs both source centers vanish, so compare the counts directly.
    have haneg : a < 0 := lt_of_not_ge ha
    have hcenterZero : ((0 : ℝ) / κ) ^ ((3 : ℝ) / 2) = 0 := by
      rw [zero_div, Real.zero_rpow (by norm_num)]
    have hcenter : center a = 0 := by
      simpa only [center, max_eq_right haneg.le] using hcenterZero
    -- Readout uniqueness transfers almost-sure ray finiteness to this same law.
    obtain ⟨Q, φ, hφ, hQ⟩ := exists_detrended_clock_subseq s
    have hPQ : P = Q := detrended_clock_readout_unique s P Q hP
      (fun _ _ rank hN => detrended_clock_subseq_readout s Q φ hφ hQ rank hN)
    have hfinite : ∀ᵐ v ∂μ, ∀ t : ℝ, {i | t < v i}.Finite := by
      dsimp only [μ]
      rw [hPQ]
      exact detrended_clock_subseq_finite_upper_rays s Q φ hφ hQ
    have hsub : ∀ᵐ v ∂μ, v ∈ {v | b ≤ |count a v - center a|} →
        v ∈ {v | b ≤ |count 0 v - ((0 : ℝ) / κ) ^ ((3 : ℝ) / 2)|} := by
      filter_upwards [hfinite] with v hv h
      have hindices : {i | -a < v i} ⊆ {i | -(0 : ℝ) < v i} :=
        fun i hi => lt_trans (neg_lt_neg haneg) hi
      have hcount : count a v ≤ count 0 v := by
        exact Nat.cast_le.mpr (Set.ncard_le_ncard hindices (hv (-0)))
      change b ≤ |count a v - center a| at h
      change b ≤ |count 0 v - ((0 : ℝ) / κ) ^ ((3 : ℝ) / 2)|
      rw [hcenter, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)] at h
      rw [hcenterZero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
      exact h.trans hcount
    have hbzero : α * Real.log (max 0 2) < b := by
      rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 2)]
      rwa [max_eq_right (haneg.le.trans (by norm_num : (0 : ℝ) ≤ 2))] at hb
    exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)).trans
      (hnonneg 0 le_rfl hbzero)

/-- For an actual detrended clock, the rank and strict-ray count describe the
same cutoff events, as in Dauvergne–Virág Corollary 5.3, equations (42)–(43).
The ordering and escape to minus infinity are supplied by
`detrended_clock_subseq_strictAnti` and `detrended_clock_subseq_tendsto_atBot`. -/
theorem detrended_clock_rank_ray_count_ae (s u : ℝ) (j : ℕ)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (i : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) - s ^ 2)))) :
    ∀ᵐ v ∂(P : Measure (ℕ → ℝ)),
      (u < v j ↔ j < {i | u < v i}.ncard) ∧
      (v j ≤ u ↔ {i | u < v i}.ncard ≤ j) := by
  obtain ⟨Q, φ, hφ, hQ⟩ := exists_detrended_clock_subseq s
  have hPQ : P = Q := detrended_clock_readout_unique s P Q hP
    (fun _ _ rank hN => detrended_clock_subseq_readout s Q φ hφ hQ rank hN)
  subst P
  filter_upwards [detrended_clock_subseq_strictAnti s Q φ hφ hQ,
    detrended_clock_subseq_tendsto_atBot s Q φ hφ hQ] with v hv hd
  -- The indices above a cutoff form an initial segment of the ordered path.
  obtain ⟨k, hk⟩ := tendsto_atTop_atBot.mp hd u
  have hex : ∃ k, v k ≤ u := ⟨k, hk k le_rfl⟩
  have hprefix : {i | u < v i} = Iio (Nat.find hex) := by
    ext i
    exact ⟨fun hi => lt_of_not_ge fun h =>
      (not_le_of_gt hi) ((hv.antitone h).trans (Nat.find_spec hex)),
      fun hi => lt_of_not_ge fun h => (not_le_of_gt hi) (Nat.find_min' hex h)⟩
  have hmem : u < v j ↔ j < {i | u < v i}.ncard := by
    change j ∈ {i | u < v i} ↔ j < {i | u < v i}.ncard
    rw [hprefix, ncard_Iio_nat]
    rfl
  exact ⟨hmem, by simpa only [not_lt] using not_congr hmem⟩

/-- The upper-particle cutoff has the logarithmic bound used in the moderate
regime of Dauvergne–Virág Corollary 5.3, equation (43). -/
theorem dv_rigidity_upper_cutoff_log (α : ℝ) (hα : 0 < α) :
    ∃ β : ℝ, 0 < β ∧ ∀ (i m : ℝ), 1 ≤ i → 0 ≤ m →
      β * Real.log (i + 1) < m →
      α * Real.log (max ((3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
        i ^ ((2 : ℝ) / 3) - m * i ^ (-(1 : ℝ) / 3)) 2) < m / 5 := by
  refine ⟨15 * α, by positivity, ?_⟩
  intro i m hi hm hlarge
  let k : ℝ := (3 * Real.pi / 2) ^ ((2 : ℝ) / 3)
  have hk : 0 < k := Real.rpow_pos_of_pos (by positivity) _
  have hk3 : k ≤ 3 := by
    have hp : 0 < 3 * Real.pi / 2 := by positivity
    have hpow : k ^ (3 : ℝ) = (3 * Real.pi / 2) ^ (2 : ℕ) := by
      dsimp [k]
      rw [← Real.rpow_mul hp.le]
      norm_num [Real.rpow_natCast]
    have hcube : k ^ (3 : ℝ) ≤ (3 : ℝ) ^ (3 : ℝ) := by
      rw [hpow]
      nlinarith [Real.pi_pos, Real.pi_lt_d2, sq_nonneg (Real.pi - 3)]
    exact (Real.rpow_le_rpow_iff hk.le (by norm_num) (by norm_num)).mp hcube
  have hipow : i ^ ((2 : ℝ) / 3) ≤ i := by
    calc
      _ ≤ i ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hi (by norm_num)
      _ = i := Real.rpow_one _
  have hy : k * i ^ ((2 : ℝ) / 3) - m * i ^ (-(1 : ℝ) / 3) ≤
      3 * (i + 1) := by
    have hprod := mul_le_mul hk3 hipow (Real.rpow_nonneg (by linarith) _) (by norm_num)
    have hn : 0 ≤ m * i ^ (-(1 : ℝ) / 3) := by positivity
    linarith
  have hmax : max (k * i ^ ((2 : ℝ) / 3) - m * i ^ (-(1 : ℝ) / 3)) 2 ≤
      3 * (i + 1) := max_le hy (by linarith)
  have hlog' := Real.log_le_log (show (0 : ℝ) < max
    (k * i ^ ((2 : ℝ) / 3) - m * i ^ (-(1 : ℝ) / 3)) 2 by
      exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)) hmax
  have hlog2 : Real.log 2 ≤ Real.log (i + 1) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog3 : Real.log 3 ≤ 2 * Real.log 2 := by
    have h := Real.log_le_log (show (0 : ℝ) < 3 by norm_num) (show (3 : ℝ) ≤ 4 by norm_num)
    have he : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
      ring
    rw [he] at h
    linarith
  rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by linarith : i + 1 ≠ 0)] at hlog'
  dsimp [k] at hlog'
  nlinarith [mul_le_mul_of_nonneg_left hlog' hα.le,
    mul_le_mul_of_nonneg_left hlog2 hα.le,
    mul_le_mul_of_nonneg_left hlog3 hα.le]

/-- The lower-particle cutoff in Dauvergne–Virág Corollary 5.3, equation (42),
has a logarithmic majorant for every nonnegative displacement. -/
theorem dv_rigidity_lower_cutoff_log_bound (i m : ℝ) (hi : 1 ≤ i) (hm : 0 ≤ m) :
    Real.log (max ((3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
      i ^ ((2 : ℝ) / 3) + m * i ^ (-(1 : ℝ) / 3)) 2) ≤
      Real.log 3 + Real.log (i + 1) + Real.log (m + 1) := by
  let k : ℝ := (3 * Real.pi / 2) ^ ((2 : ℝ) / 3)
  have hk : 0 < k := Real.rpow_pos_of_pos (by positivity) _
  have hk3 : k ≤ 3 := by
    have hp : 0 < 3 * Real.pi / 2 := by positivity
    have hpow : k ^ (3 : ℝ) = (3 * Real.pi / 2) ^ (2 : ℕ) := by
      dsimp [k]
      rw [← Real.rpow_mul hp.le]
      norm_num [Real.rpow_natCast]
    have hcube : k ^ (3 : ℝ) ≤ (3 : ℝ) ^ (3 : ℝ) := by
      rw [hpow]
      nlinarith [Real.pi_pos, Real.pi_lt_d2, sq_nonneg (Real.pi - 3)]
    exact (Real.rpow_le_rpow_iff hk.le (by norm_num) (by norm_num)).mp hcube
  -- Bound both powers using i ≥ 1, then enlarge to a product.
  have hp : i ^ ((2 : ℝ) / 3) ≤ i := by
    calc
      _ ≤ i ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hi (by norm_num)
      _ = i := Real.rpow_one _
  have hn : i ^ (-(1 : ℝ) / 3) ≤ 1 := by
    calc
      _ ≤ i ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hi (by norm_num)
      _ = 1 := Real.rpow_zero _
  have hprod := mul_le_mul hk3 hp (Real.rpow_nonneg (by linarith) _) (by norm_num)
  have hterm := mul_le_mul_of_nonneg_left hn hm
  have hmax : max (k * i ^ ((2 : ℝ) / 3) + m * i ^ (-(1 : ℝ) / 3)) 2 ≤
      3 * (i + 1) * (m + 1) := by
    apply max_le
    · nlinarith [mul_nonneg (show 0 ≤ i by linarith) hm]
    · nlinarith [mul_nonneg (show 0 ≤ i by linarith) hm]
  have hlog := Real.log_le_log (show (0 : ℝ) < max
      (k * i ^ ((2 : ℝ) / 3) + m * i ^ (-(1 : ℝ) / 3)) 2 by
        exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)) hmax
  rw [Real.log_mul (by positivity : (3 : ℝ) * (i + 1) ≠ 0) (by positivity : m + 1 ≠ 0),
    Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by positivity : i + 1 ≠ 0)] at hlog
  exact hlog

/-- The lower-particle cutoff of Dauvergne–Virág Corollary 5.3, equation (42),
meets the count threshold whenever the displacement exceeds the rank logarithmic threshold. -/
theorem dv_rigidity_lower_cutoff_log (α : ℝ) (hα : 0 < α) :
    ∃ β : ℝ, 0 < β ∧ ∀ (i m : ℝ), 1 ≤ i → 0 ≤ m →
      β * Real.log (i + 1) < m →
      α * Real.log (max ((3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
        i ^ ((2 : ℝ) / 3) + m * i ^ (-(1 : ℝ) / 3)) 2) < m / 5 := by
  let C : ℝ := 20 * α + 1
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hCpos : 0 < C := by linarith
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let D := Real.log 3 + Real.log C + 1
  have hD : 1 ≤ D := by dsimp [D]; linarith
  let β := 40 * (α + 1) * D / Real.log 2
  have hβ : 0 < β := by dsimp [β]; positivity
  refine ⟨β, hβ, ?_⟩
  intro i m hi hm hlarge
  have hli : Real.log 2 ≤ Real.log (i + 1) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hli0 : 0 < Real.log (i + 1) := hlog2.trans_le hli
  -- The elementary logarithm inequality supplies a linear bound with small slope.
  have hlin : Real.log (m + 1) ≤ m / C + Real.log C := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (m + 1) / C by positivity)
    rw [Real.log_div (by positivity : m + 1 ≠ 0) (ne_of_gt hCpos)] at h
    have hc : (m + 1) / C - 1 ≤ m / C := by
      have : 1 / C ≤ 1 := (div_le_one hCpos).2 hC
      rw [add_div]
      linarith
    linarith
  have hbase := dv_rigidity_lower_cutoff_log_bound i m hi hm
  have hβbound : 40 * (α + 1) * D ≤ β * Real.log (i + 1) := by
    dsimp [β]
    have h := mul_le_mul_of_nonneg_left hli
      (show 0 ≤ 40 * (α + 1) * D / Real.log 2 by positivity)
    have he : 40 * (α + 1) * D / Real.log 2 * Real.log 2 =
        40 * (α + 1) * D := div_mul_cancel₀ _ (ne_of_gt hlog2)
    linarith
  have hconst : α * (Real.log 3 + Real.log C) ≤ m / 40 := by
    have : α * (Real.log 3 + Real.log C) ≤ (α + 1) * D := by
      dsimp [D]; nlinarith
    linarith
  have hlogi : α * Real.log (i + 1) ≤ m / 40 := by
    have hβlarge : 40 * α ≤ β := by
      dsimp [β]
      have hlog2le : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      have : 40 * α * Real.log 2 ≤ 40 * (α + 1) * D := by nlinarith
      exact (le_div_iff₀ hlog2).2 this
    have := mul_le_mul_of_nonneg_right hβlarge hli0.le
    linarith
  have hlinear : α * (m / C) ≤ m / 20 := by
    have : α / C ≤ 1 / 20 := by
      apply (div_le_iff₀ hCpos).2
      dsimp [C]; linarith
    have hh := mul_le_mul_of_nonneg_right this hm
    have he : α * (m / C) = (α / C) * m := by ring
    rw [he]
    linarith
  have hsum := mul_le_mul_of_nonneg_left hbase hα.le
  have hlins := mul_le_mul_of_nonneg_left hlin hα.le
  nlinarith

/-- The large-deviation arithmetic in the proof of Dauvergne–Virág
Corollary 5.3: the positive tail exponent dominates `m / 5` once the
displacement is at least `5 * i`. -/
theorem dv_rigidity_large_tail_exponent {i m r : ℝ}
    (hi : 0 < i) (hm : 5 * i ≤ m)
    (hr : 2 * m * i ^ (-(1 : ℝ) / 3) / 5 ≤ r) :
    m / 5 ≤ (2 / 3 : ℝ) * r ^ ((3 : ℝ) / 2) := by
  have hmpos : 0 < m := by linarith
  let b := i ^ (-(1 : ℝ) / 3)
  have hb : 0 < b := Real.rpow_pos_of_pos hi _
  have hb3 : b ^ 3 = i⁻¹ := by
    dsimp [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hi.le]
    norm_num [Real.rpow_neg_one]
  have hr0 : 0 ≤ r := by
    have : 0 ≤ 2 * m * b / 5 := by positivity
    exact this.trans hr
  have hcube : (2 * m * b / 5) ^ 3 ≤ r ^ 3 :=
    pow_le_pow_left₀ (by positivity) hr 3
  have hproduct : i * b ^ 3 = 1 := by rw [hb3, mul_inv_cancel₀ (ne_of_gt hi)]
  have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
  have hlarge : (8 / 25 : ℝ) * m ^ 2 ≤ r ^ 3 := by
    have hh : 5 * i * m ^ 2 ≤ m * m ^ 2 :=
      mul_le_mul_of_nonneg_right hm hm2
    have hh' := mul_le_mul_of_nonneg_right hh (le_of_lt (pow_pos hb 3))
    nlinarith [hcube, hproduct]
  have hsquare : (m / 2) ^ 2 ≤ (r ^ ((3 : ℝ) / 2)) ^ 2 := by
    have he : (r ^ ((3 : ℝ) / 2)) ^ 2 = r ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0]
      norm_num [Real.rpow_natCast]
    rw [he]
    nlinarith [hlarge]
  have hp : 0 ≤ r ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hr0 _
  nlinarith
/-- Dauvergne–Virág Corollary 5.3 bounds the lower rank tail in equation (42)
for every displacement above the logarithmic threshold. The count argument
for the upper tail in equation (43) applies when the displacement is at most `5 * i.val`. -/
theorem detrended_clock_rank_tails_with_downward :
    ∃ β C : ℝ, 0 < β ∧ 0 < C ∧
      ∀ (s : ℝ) (i : ℕ+) (m : ℝ) (P : ProbabilityMeasure (ℕ → ℝ)),
        (∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
          Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
            (𝓝 (P.map (fun z (i : Fin (1 * r)) =>
              z (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) - s ^ 2)))) →
        β * Real.log ((i.val : ℝ) + 1) < m →
        (P : Measure (ℕ → ℝ)).real {v |
          v (i.val - 1) ≤ -((3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
            (i.val : ℝ) ^ ((2 : ℝ) / 3) + m * (i.val : ℝ) ^ (-(1 : ℝ) / 3))} ≤
          C * Real.exp (-m / 5) ∧
        (m ≤ 5 * i.val → (P : Measure (ℕ → ℝ)).real {v |
          -((3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
            (i.val : ℝ) ^ ((2 : ℝ) / 3) - m * (i.val : ℝ) ^ (-(1 : ℝ) / 3)) ≤
            v (i.val - 1)} ≤ C * Real.exp (-m / 5)) := by
  obtain ⟨α, C, hα, hC, hconc⟩ := detrended_clock_ray_count_concentration
  obtain ⟨β₁, hβ₁, hlower⟩ := dv_rigidity_lower_cutoff_log α hα
  obtain ⟨β₂, hβ₂, hupper⟩ := dv_rigidity_upper_cutoff_log α hα
  refine ⟨max β₁ β₂, C, lt_of_lt_of_le hβ₁ (le_max_left _ _), hC, ?_⟩
  intro s i m P hP hm
  let k := (3 * Real.pi / 2) ^ ((2 : ℝ) / 3)
  let x := k * (i.val : ℝ) ^ ((2 : ℝ) / 3) + m * (i.val : ℝ) ^ (-(1 : ℝ) / 3)
  let y := k * (i.val : ℝ) ^ ((2 : ℝ) / 3) - m * (i.val : ℝ) ^ (-(1 : ℝ) / 3)
  have hi : 1 ≤ (i.val : ℝ) := by exact_mod_cast i.pos
  have hlog : 0 < Real.log ((i.val : ℝ) + 1) := Real.log_pos (by linarith)
  have hmpos : 0 < m := lt_trans (mul_pos (lt_of_lt_of_le hβ₁ (le_max_left _ _)) hlog) hm
  have hm₁ : β₁ * Real.log ((i.val : ℝ) + 1) < m :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog.le) hm
  have hm₂ : β₂ * Real.log ((i.val : ℝ) + 1) < m :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog.le) hm
  have hscale := dv_rigidity_count_scale_pi_bounds (show 0 < (i.val : ℝ) by linarith) hmpos
  dsimp only at hscale
  have hx : 0 ≤ x := by dsimp [x, k]; positivity
  have hix : ((i.val - 1 : ℕ) : ℝ) ≤ i.val := by exact_mod_cast Nat.sub_le i.val 1
  -- A lower rank forces the count below its deterministic center.
  have hdown := detrended_clock_rank_ray_count_ae s (-x) (i.val - 1) P hP
  have hdownsub : ∀ᵐ v ∂(P : Measure (ℕ → ℝ)),
      v (i.val - 1) ≤ -x →
      m / 5 ≤ |({j | -x < v j}.ncard : ℝ) - (max x 0 / k) ^ ((3 : ℝ) / 2)| := by
    filter_upwards [hdown] with v hv h
    have hn : ({j | -x < v j}.ncard : ℝ) ≤ i.val :=
      le_trans (by exact_mod_cast (hv.2.mp h)) hix
    rw [max_eq_left hx]
    have hs := hscale.1
    change m / 5 ≤ (x / k) ^ ((3 : ℝ) / 2) - i.val at hs
    exact le_trans (by linarith) (neg_le_abs _)
  -- Atomlessness turns the non-strict upper rank event into a strict one.
  obtain ⟨Q, φ, hφ, hQ⟩ := exists_detrended_clock_subseq s
  have hPQ : P = Q := detrended_clock_readout_unique s P Q hP
    (fun _ _ rank hN => detrended_clock_subseq_readout s Q φ hφ hQ rank hN)
  have hnull : (P : Measure (ℕ → ℝ)) {v | v (i.val - 1) = -y} = 0 := by
    rw [hPQ]
    exact detrended_clock_subseq_coordinate_atomless s Q φ hφ hQ (i.val - 1) (-y)
  have hne : ∀ᵐ v ∂(P : Measure (ℕ → ℝ)), v (i.val - 1) ≠ -y := by
    apply ae_iff.mpr
    simpa only [Set.mem_ofPred_eq, not_not] using hnull
  have hup := detrended_clock_rank_ray_count_ae s (-y) (i.val - 1) P hP
  have hupsub (hmupper : m ≤ 5 * i.val) : ∀ᵐ v ∂(P : Measure (ℕ → ℝ)),
      -y ≤ v (i.val - 1) →
      m / 5 ≤ |({j | -y < v j}.ncard : ℝ) - (max y 0 / k) ^ ((3 : ℝ) / 2)| := by
    filter_upwards [hup, hne] with v hv hne' h
    have hn : (i.val : ℝ) ≤ ({j | -y < v j}.ncard : ℝ) := by
      have hn' := hv.1.mp (lt_of_le_of_ne h (Ne.symm hne'))
      have hn'' : i.val ≤ {j | -y < v j}.ncard := by omega
      exact_mod_cast hn''
    have hs := hscale.2.1
    have hmin : min (i.val : ℝ) (m / 5) = m / 5 := min_eq_right (by linarith)
    rw [hmin] at hs
    change m / 5 ≤ (i.val : ℝ) - (max y 0 / k) ^ ((3 : ℝ) / 2) at hs
    exact le_trans (by linarith) (le_abs_self _)
  constructor
  · calc
      _ ≤ (P : Measure (ℕ → ℝ)).real {v | m / 5 ≤
          |({j | -x < v j}.ncard : ℝ) - (max x 0 / k) ^ ((3 : ℝ) / 2)|} := by
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        exact hdownsub
      _ ≤ C * Real.exp (-(m / 5)) := hconc s x (m / 5) P hP (hlower _ _ hi hmpos.le hm₁)
      _ = _ := by rw [neg_div]
  · intro hmupper
    calc
      _ ≤ (P : Measure (ℕ → ℝ)).real {v | m / 5 ≤
          |({j | -y < v j}.ncard : ℝ) - (max y 0 / k) ^ ((3 : ℝ) / 2)|} := by
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        exact hupsub hmupper
      _ ≤ C * Real.exp (-(m / 5)) := hconc s y (m / 5) P hP (hupper _ _ hi hmpos.le hm₂)
      _ = _ := by rw [neg_div]

end PathLaws.DL
