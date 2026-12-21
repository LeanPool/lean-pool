/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryOrderedFDD
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryCountLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryContourTraceDivergence
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryShiftedCompactTrace
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryFiniteCDF

/-! # Brownian airy ordered gap -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology NNReal

namespace PathLaws
open PathLaws.DL

open Classical in
/-- The pointwise event inclusion for the auxiliary padded-interval covering
argument, proved by `close_pair_mem_padded_interval`. -/
theorem compact_coordinate_gap_subset_padded_union {n : ℕ} (z : Fin n → ℝ)
    (r : ℕ) (R δ : ℝ) (hδ : 0 < δ) :
    {_w : Unit | ∃ i j : Fin n, i.val < r ∧ j.val < r ∧ i ≠ j ∧
      z i ∈ Set.Icc (-R) R ∧ z j ∈ Set.Icc (-R) R ∧ |z i - z j| ≤ δ} ⊆
    ⋃ k ∈ Finset.range (⌊2 * R / δ⌋₊ + 1),
      {_w : Unit | 2 ≤ (Finset.univ.filter fun i : Fin n =>
        z i ∈ Set.Ioc (-R - δ + k * δ) (-R + (k + 2) * δ)).card} := by
  intro _ hw
  obtain ⟨i, j, _, _, hij, hi, hj, hgap⟩ := hw
  -- Order the two values, then apply the overlapping interval cover.
  have hcover : ∃ k : ℕ, k < ⌊2 * R / δ⌋₊ + 1 ∧
      z i ∈ Set.Ioc (-R - δ + k * δ) (-R + (k + 2) * δ) ∧
      z j ∈ Set.Ioc (-R - δ + k * δ) (-R + (k + 2) * δ) := by
    rcases le_total (z i) (z j) with h | h
    · obtain ⟨k, hk, hki, hkj⟩ := close_pair_mem_padded_interval R δ _ _ hδ hi.1 hi.2 h (by
        have := (abs_le.mp hgap).1
        linarith)
      exact ⟨k, hk, hki, hkj⟩
    · obtain ⟨k, hk, hkj, hki⟩ := close_pair_mem_padded_interval R δ _ _ hδ hj.1 hj.2 h (by
        have := (abs_le.mp hgap).2
        linarith)
      exact ⟨k, hk, hki, hkj⟩
  obtain ⟨k, hk, hki, hkj⟩ := hcover
  refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hk, ?_⟩⟩
  -- Both distinct row indices lie in the filtered finite set.
  have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ.filter (fun i =>
      z i ∈ Set.Ioc (-R - δ + k * δ) (-R + (k + 2) * δ)) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp_all
  have hc := Finset.card_le_card hsub
  simpa [hij] using hc

open Classical in
/-- Auxiliary direct prelimit compact-height gap estimate. It applies
`brownianMelonLaw_padded_interval_union_bound` to the pointwise inclusion
`compact_coordinate_gap_subset_padded_union`. Scaling convention: DOV
`T:airy-line`. -/
theorem brownianMelonLaw_compact_coordinate_gap_bound (y R : ℝ) (hR : 0 ≤ R) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      let h := (n : ℝ) ^ (-(1 / 3 : ℝ))
      let τ := 1 + 2 * y * h
      let center := 2 * Real.sqrt n + 2 * y * (n : ℝ) ^ (1 / 6 : ℝ)
      let z (w : Fin n → NonnegativePath) (i : Fin n) :=
        (w i (Real.toNNReal τ) - center) / Real.sqrt h
      let P : Measure (Fin n → NonnegativePath) := brownianMelonLaw n
      P.real {w | ∃ i j : Fin n, i.val < r ∧ j.val < r ∧ i ≠ j ∧
        z w i ∈ Set.Icc (-R) R ∧ z w j ∈ Set.Icc (-R) R ∧
        |z w i - z w j| ≤ δ} ≤ 9 * A^2 * (2 * R + δ) * δ := by
  obtain ⟨A, hA, hbound⟩ := brownianMelonLaw_padded_interval_union_bound y R hR
  refine ⟨A, hA, ?_⟩
  filter_upwards [hbound] with n hn
  intro r δ hδ hδ₁
  -- The pointwise cover transfers to probability by monotonicity.
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hn δ hδ hδ₁).2
  intro w hw
  have hc := compact_coordinate_gap_subset_padded_union (fun i =>
    (w i (Real.toNNReal (1 + 2 * y * (n : ℝ) ^ (-(1 / 3 : ℝ)))) -
      (2 * Real.sqrt n + 2 * y * (n : ℝ) ^ (1 / 6 : ℝ))) /
        Real.sqrt ((n : ℝ) ^ (-(1 / 3 : ℝ)))) r R δ hδ (a := ()) hw
  simpa only [Set.mem_iUnion, Set.mem_ofPred_eq] using hc

open Classical in
/-- Auxiliary direct prelimit gap estimate supporting the formalization of H3. This conclusion
applies brownianMelonLaw_compact_coordinate_gap_bound to the finite Brownian melon. Corwin–Hammond
Proposition 3.12 obtains H3 using limiting determinantal simplicity and ordered weak convergence. -/
theorem brownianMelonLaw_eventually_compact_coordinate_gap (y R ε : ℝ)
    (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
      let h := (n : ℝ) ^ (-(1 / 3 : ℝ))
      let τ := 1 + 2 * y * h
      let center := 2 * Real.sqrt n + 2 * y * (n : ℝ) ^ (1 / 6 : ℝ)
      let z (w : Fin n → NonnegativePath) (i : Fin n) :=
        (w i (Real.toNNReal τ) - center) / Real.sqrt h
      (brownianMelonLaw n : Measure (Fin n → NonnegativePath)).real
        {w | ∃ i j : Fin n, i.val < r ∧ j.val < r ∧ i ≠ j ∧
          z w i ∈ Set.Icc (-R) R ∧ z w j ∈ Set.Icc (-R) R ∧
          |z w i - z w j| ≤ δ} < ε := by
  obtain ⟨A, hA, hbound⟩ := brownianMelonLaw_compact_coordinate_gap_bound y R hR
  let B := 9 * A^2 * (2 * R + 1) + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let δ := min 1 (ε / (2 * B))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε / (2 * B) := min_le_right _ _
  have hsmall : B * δ ≤ ε / 2 := by
    have := (le_div_iff₀ (show 0 < 2 * B by positivity)).mp hδε
    nlinarith
  refine ⟨δ, hδ, hδ₁, ?_⟩
  filter_upwards [hbound] with n hn
  intro r
  -- The uniform grid estimate is linear in the mesh on this range.
  have hp := hn r δ hδ hδ₁
  have hcoeff : 9 * A^2 * (2 * R + δ) ≤ B := by
    dsimp [B]
    nlinarith [sq_nonneg A, mul_nonneg (sq_nonneg A) (show 0 ≤ 1 - δ by linarith)]
  have ht := mul_le_mul_of_nonneg_right hcoeff hδ.le
  nlinarith


open Classical in
/-- The physical equal-time diagonal converges pointwise to the Airy diagonal.
The scaling is DOV `T:airy-line`; the accepted Lean input is
`tendsto_brownian_edge_fredholm_entry`. -/
theorem tendsto_brownian_edge_equal_time_diagonal (y u : ℝ) :
    Tendsto (fun n : ℕ =>
      let h := (n : ℝ) ^ (-(1 / 3 : ℝ))
      let τ := 1 + 2 * y * h
      let center := 2 * Real.sqrt n + 2 * y * (n : ℝ) ^ (1 / 6 : ℝ)
      (Real.sqrt h / Real.sqrt τ) * hermiteExtendedFiniteKernel n 0
        ((center + Real.sqrt h * u) / Real.sqrt τ)
        ((center + Real.sqrt h * u) / Real.sqrt τ)) atTop
      (𝓝 (physicalAirySpectralKernel 0 (u + y^2) (u + y^2))) := by
  -- At equal clocks the gauge is one and the time difference is zero.
  simpa only [sub_self, mul_zero, Real.exp_zero, one_mul] using
    tendsto_brownian_edge_fredholm_entry y y u u

open Classical in
/-- A count with variance at most its mean has a small lower tail when its
mean is large. Source: `ProbabilityTheory.meas_ge_le_variance_div_sq`. -/
theorem measure_count_lower_tail_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (C : Ω → ℕ)
    (hI : Integrable (fun ω => (C ω : ℝ)) μ)
    (hI₂ : Integrable (fun ω => (C ω : ℝ) ^ 2) μ)
    (hvar : ProbabilityTheory.variance (fun ω => (C ω : ℝ)) μ ≤
      ∫ ω, (C ω : ℝ) ∂μ) (r : ℕ)
    (hm : (r : ℝ) < ∫ ω, (C ω : ℝ) ∂μ) :
    μ.real {ω | C ω ≤ r} ≤
      (∫ ω, (C ω : ℝ) ∂μ) / ((∫ ω, (C ω : ℝ) ∂μ) - r)^2 := by
  let m := ∫ ω, (C ω : ℝ) ∂μ
  have hd : 0 < m - r := sub_pos.mpr hm
  have hlp : MemLp (fun ω => (C ω : ℝ)) 2 μ :=
    (memLp_two_iff_integrable_sq hI.aestronglyMeasurable).2 hI₂
  -- Every count below the rank deviates from the mean by at least the gap.
  have hsub : {ω | C ω ≤ r} ⊆ {ω | m - r ≤ |(C ω : ℝ) - m|} := by
    intro ω hω
    have hc : (C ω : ℝ) ≤ r := by exact_mod_cast hω
    change m - (r : ℝ) ≤ |(C ω : ℝ) - m|
    have ha := neg_le_abs ((C ω : ℝ) - m)
    linarith
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq (μ := μ) hlp hd
  change μ {ω | m - r ≤ |(C ω : ℝ) - m|} ≤ _ at hcheb
  have hv : ProbabilityTheory.variance (fun ω => (C ω : ℝ)) μ / (m - r)^2 ≤
      m / (m - r)^2 := div_le_div_of_nonneg_right hvar (sq_nonneg _)
  -- Transfer the bound from extended nonnegative reals to real probabilities.
  calc
    μ.real {ω | C ω ≤ r} ≤ μ.real {ω | m - r ≤ |(C ω : ℝ) - m|} :=
      measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ProbabilityTheory.variance (fun ω => (C ω : ℝ)) μ / (m - r)^2 := by
      have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      simpa [measureReal_def, ENNReal.toReal_ofReal (div_nonneg
        (ProbabilityTheory.variance_nonneg _ _) (sq_nonneg _))] using ht
    _ ≤ _ := hv

open Classical in
/-- Auxiliary H2 Chebyshev estimate for the actual interval count, using
`brownianMelonLaw_interval_count_variance_le_mean` and
`measure_count_lower_tail_le`. Scaling convention: DOV `T:airy-line`. -/
theorem brownianMelonLaw_interval_count_lower_tail (N : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0) (center scale a b : ℝ) (hscale : 0 < scale)
    (r : ℕ) :
    let C (w : Fin N → NonnegativePath) := (Finset.univ.filter (fun i : Fin N =>
      (w i (t 0) - center) / scale ∈ Set.Ioc a b)).card
    let P : Measure (Fin N → NonnegativePath) := brownianMelonLaw N
    let m := ∫ w, (C w : ℝ) ∂P
    (r : ℝ) < m → P.real {w | C w ≤ r} ≤ m / (m - r)^2 := by
  intro C P m hm
  -- The determinant moment formula provides integrability of the count.
  have hI := (brownianMelonLaw_interval_count_moments_scaled
    N t ht center scale a b hscale).2.1
  -- Its square is integrable and its variance is bounded by its mean.
  have hv := brownianMelonLaw_interval_count_variance_le_mean N t ht center scale a b hscale
  exact measure_count_lower_tail_le P C hI hv.2.1 hv.2.2.2 r hm


open Classical in
/-- Auxiliary H2 compact trace convergence by dominated convergence. Inputs:
`brownian_scaled_equal_time_kernel_compact_bound` and
`tendsto_brownian_edge_equal_time_diagonal`; scaling convention: DOV
`T:airy-line`. -/
theorem tendsto_brownian_edge_diagonal_integral (y R : ℝ) (hR : 0 ≤ R) :
    let F (n : ℕ) (u : ℝ) :=
      let h := (n : ℝ) ^ (-(1 / 3 : ℝ))
      let τ := 1 + 2 * y * h
      let center := 2 * Real.sqrt n + 2 * y * (n : ℝ) ^ (1 / 6 : ℝ)
      (Real.sqrt h / Real.sqrt τ) * hermiteExtendedFiniteKernel n 0
        ((center + Real.sqrt h * u) / Real.sqrt τ)
        ((center + Real.sqrt h * u) / Real.sqrt τ)
    let G (u : ℝ) := physicalAirySpectralKernel 0 (u + y^2) (u + y^2)
    IntegrableOn G (Set.Ioc (-R) 0) ∧
    Tendsto (fun n => ∫ u in Set.Ioc (-R) 0, F n u) atTop
      (𝓝 (∫ u in Set.Ioc (-R) 0, G u)) := by
  intro F G
  obtain ⟨A, hA, hbound⟩ := brownian_scaled_equal_time_kernel_compact_bound y R hR
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-R) 0)
  -- Every finite diagonal is continuous in the observed height.
  have hcont (n : ℕ) : Continuous (F n) := by
    let h := (n : ℝ) ^ (-(1 / 3 : ℝ))
    let τ := 1 + 2 * y * h
    let center := 2 * Real.sqrt n + 2 * y * (n : ℝ) ^ (1 / 6 : ℝ)
    let φ (u : ℝ) := (center + Real.sqrt h * u) / Real.sqrt τ
    have hφ : Continuous φ := by fun_prop
    exact ((continuous_hermiteExtendedFiniteKernel n 0).comp (hφ.prodMk hφ)).const_mul _
  have hlim (u : ℝ) : Tendsto (fun n => F n u) atTop (𝓝 (G u)) :=
    tendsto_brownian_edge_equal_time_diagonal y u
  have hmaj : Integrable (fun _ : ℝ => A) μ := integrableOn_const (by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top)
  have hmeas : AEStronglyMeasurable G μ :=
    aestronglyMeasurable_of_tendsto_ae _ (fun n => (hcont n).aestronglyMeasurable)
      (Filter.Eventually.of_forall hlim)
  -- Pass the eventual uniform bound to the limit on the interval.
  have hGbound : ∀ᵐ u ∂μ, ‖G u‖ ≤ A := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    apply le_of_tendsto (hlim u).norm
    filter_upwards [hbound] with n hn
    simpa only [Real.norm_eq_abs] using (hn u u hu.1.le hu.1.le).2
  refine ⟨hmaj.mono' hmeas hGbound, ?_⟩
  -- Dominated convergence interchanges the fixed-window integral and limit.
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => A)
  · exact Filter.Eventually.of_forall fun n => (hcont n).aestronglyMeasurable
  · filter_upwards [hbound] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simpa only [Real.norm_eq_abs] using (hn u u hu.1.le hu.1.le).2
  · exact hmaj
  · exact Filter.Eventually.of_forall hlim


open Classical in
/-- Auxiliary H2 convergence of the actual interval-count mean to the compact
Airy trace. Inputs: `brownianMelonLaw_interval_count_variance_le_mean` and
`tendsto_brownian_edge_diagonal_integral`; scaling convention: DOV
`T:airy-line`. -/
theorem tendsto_brownianMelonLaw_compact_interval_mean (y R : ℝ) (hR : 0 ≤ R) :
    let C (n : ℕ) (w : Fin n → NonnegativePath) :=
      let h := (n : ℝ) ^ (-(1 / 3 : ℝ))
      let τ := 1 + 2 * y * h
      let center := 2 * Real.sqrt n + 2 * y * (n : ℝ) ^ (1 / 6 : ℝ)
      (Finset.univ.filter (fun i : Fin n =>
        (w i (Real.toNNReal τ) - center) / Real.sqrt h ∈ Set.Ioc (-R) 0)).card
    Tendsto (fun n : ℕ => ∫ w, (C n w : ℝ) ∂(brownianMelonLaw n : Measure _)) atTop
      (𝓝 (∫ u in Set.Ioc (-R) 0, physicalAirySpectralKernel 0 (u + y^2) (u + y^2))) := by
  intro C
  have hlim := (tendsto_brownian_edge_diagonal_integral y R hR).2
  apply hlim.congr'
  obtain ⟨A, _, hbound⟩ := brownian_scaled_equal_time_kernel_compact_bound y R hR
  filter_upwards [hbound, eventually_gt_atTop 0] with n hn hnpos
  let h := (n : ℝ) ^ (-(1 / 3 : ℝ))
  let τ := 1 + 2 * y * h
  let center := 2 * Real.sqrt n + 2 * y * (n : ℝ) ^ (1 / 6 : ℝ)
  let t : ℕ → ℝ≥0 := fun _ => Real.toNNReal τ
  have ht : 0 < τ := (hn 0 0 (by linarith) (by linarith)).1
  have ht' : 0 < t 0 := Real.toNNReal_pos.mpr ht
  have htval : (t 0 : ℝ) = τ := by simp [t, ht.le]
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.mpr
    (Real.rpow_pos_of_pos (by exact_mod_cast hnpos) _)
  have hv := (brownianMelonLaw_interval_count_variance_le_mean
    n t ht' center (Real.sqrt h) (-R) 0 hs)
  -- Sum over the single clock, then remove the interval indicator.
  rw [htval] at hv
  have hm := hv.2.2.1
  rw [hm, integral_prod _ hv.1]
  simp only [integral_count, Fin.sum_univ_one, Set.mem_ofPred_eq]
  rw [← integral_indicator measurableSet_Ioc]
  congr 1
  funext u
  simp only [Set.indicator]
  split_ifs <;> simp_all [h, τ, center]


open Classical in
/-- H2 fixed-rank lower-tail conclusion. The compact trace threshold comes
from `exists_lt_airy_shifted_compact_trace`; count-mean convergence is proved
from `tendsto_brownianMelonLaw_compact_interval_mean`; row localization uses
`rescaledBrownianMelonLaw_rows_eq_counts`. The Chebyshev and compact-count
steps are auxiliary Lean derivations. Scaling convention: DOV `T:airy-line`;
the supported source result is Corwin–Hammond Proposition 3.12, H2. -/
theorem rescaledBrownianMelonLaw_rank_lower_tail (y : ℝ) (rank : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ m : ℕ in atTop,
      let n : ℕ+ := ⟨m + 1, Nat.zero_lt_succ m⟩
      0 < rescaledMelonTime n y ∧ ∃ hr : rank < m + 1,
        (rescaledBrownianMelonLaw n : Measure (Fin n → C(ℝ, ℝ))).real
          {f | f ⟨rank, hr⟩ y ≤ -R} < ε := by
  -- Choose a compact Airy trace larger than both required thresholds.
  obtain ⟨R, hR, _, htrace⟩ := exists_lt_airy_shifted_compact_trace y (max (2 * (rank : ℝ)) (4 / ε))
  refine ⟨R, hR, ?_⟩
  let C (n : ℕ) (w : Fin n → NonnegativePath) :=
    (Finset.univ.filter fun i : Fin n =>
      (w i (Real.toNNReal (1 + 2 * y * (n : ℝ) ^ (-(1 / 3 : ℝ)))) -
        (2 * Real.sqrt n + 2 * y * (n : ℝ) ^ (1 / 6 : ℝ))) /
          Real.sqrt ((n : ℝ) ^ (-(1 / 3 : ℝ))) ∈ Set.Ioc (-R) 0).card
  let μ (n : ℕ) := ∫ w, (C n w : ℝ) ∂(brownianMelonLaw n : Measure _)
  -- Mean convergence transfers the trace bound to the finite counts.
  have hlarge : ∀ᶠ m : ℕ in atTop, max (2 * (rank : ℝ)) (4 / ε) < μ (m + 1) := by
    have hl : Tendsto μ atTop (𝓝 (∫ u in Set.Ioc (-R) 0, physicalAirySpectralKernel 0 (u + y^2) (u +
      y^2))) :=
      tendsto_brownianMelonLaw_compact_interval_mean y R hR
    exact (Filter.tendsto_add_atTop_nat 1).eventually ((tendsto_order.1 hl).1 _ htrace)
  have hguards := brownian_edge_finite_clocks_and_ranks
    (fun _ : Fin 1 => y) (fun _ => rank)
  -- Chebyshev’s quotient is at most four divided by the mean.
  have harith : ∀ μ : ℝ,
      max (2 * (rank : ℝ)) (4 / ε) < μ →
        μ / (μ - (rank : ℝ)) ^ 2 < ε := by
    intro μ hμ
    have htwo : 2 * (rank : ℝ) < μ :=
      (le_max_left _ _).trans_lt hμ
    have hfour : 4 / ε < μ :=
      (le_max_right _ _).trans_lt hμ
    have hr0 : 0 ≤ (rank : ℝ) := Nat.cast_nonneg _
    have hrμ : (rank : ℝ) < μ := by
      nlinarith
    have hμpos : 0 < μ := by
      nlinarith
    have hdiff : 0 < μ - (rank : ℝ) := sub_pos.mpr hrμ
    have hhalf : μ / 2 ≤ μ - (rank : ℝ) := by
      nlinarith
    have hsquare :
        (μ / 2) * (μ / 2) ≤
          (μ - (rank : ℝ)) * (μ - (rank : ℝ)) :=
      mul_self_le_mul_self (by positivity) hhalf
    have hfirst : μ / (μ - (rank : ℝ)) ^ 2 ≤ 4 / μ := by
      apply (div_le_div_iff₀ (sq_pos_of_pos hdiff) hμpos).2
      nlinarith [hsquare]
    have hsecond : 4 / μ < ε := by
      apply (div_lt_iff₀ hμpos).2
      have hcross : 4 < μ * ε := (div_lt_iff₀ hε).1 hfour
      nlinarith
    exact hfirst.trans_lt hsecond
  filter_upwards [hlarge, hguards] with m hμ hguards
  have htime := (hguards 0).1
  have hr := (hguards 0).2
  dsimp only
  let n : ℕ+ := ⟨m + 1, Nat.zero_lt_succ m⟩
  refine ⟨htime, hr, ?_⟩
  have hμrank : (rank : ℝ) < μ (m + 1) := by
    have htwo := (le_max_left (2 * (rank : ℝ)) (4 / ε)).trans_lt hμ
    have hr0 : 0 ≤ (rank : ℝ) := Nat.cast_nonneg _
    linarith
  let t : ℕ → ℝ≥0 := fun _ => Real.toNNReal (rescaledMelonTime n y)
  have ht : 0 < t 0 := Real.toNNReal_pos.mpr htime
  have hs : 0 < Real.sqrt ((n : ℝ) ^ (-(1 / 3 : ℝ))) :=
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast n.pos) _)
  -- Apply the variance bound to the count in the selected interval.
  have htail := brownianMelonLaw_interval_count_lower_tail n t ht
    (2 * Real.sqrt (n : ℝ) + 2 * y * (n : ℝ) ^ (1 / 6 : ℝ))
    (Real.sqrt ((n : ℝ) ^ (-(1 / 3 : ℝ)))) (-R) 0 hs rank
  have htail' : (brownianMelonLaw n : Measure (Fin n → NonnegativePath)).real
      {w | C (m + 1) w ≤ rank} ≤ μ (m + 1) / (μ (m + 1) - rank)^2 := by
    apply htail
    exact hμrank
  refine lt_of_le_of_lt ?_ (htail'.trans_lt (harith _ hμ))
  -- Transfer the singleton row event to the strict-exceedance count event.
  have heq := rescaledBrownianMelonLaw_rows_eq_counts (n := n)
    (fun _ : Fin 1 => y) (fun _ => (⟨rank, hr⟩ : Fin n)) (fun _ => -R)
    (fun _ => htime)
  simp only [Fin.forall_fin_one] at heq
  rw [heq]
  -- The selected interval is contained in the strict-exceedance set.
  apply measureReal_mono _ (measure_ne_top _ _)
  intro w hw
  exact (Finset.card_le_card (by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩)).trans hw

end PathLaws
