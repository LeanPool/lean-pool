/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import LeanPool.MandelbrotLocalConnectivity.Surface

/-! ## 1. A maximum principle in the strip -/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory ENNReal
open scoped Real


noncomputable section
namespace MLC.Surf
open Funnel (S isOpen_S S_mono)

/-- Uniformity along a compact set of a horizontal line. -/
lemma tube {h y₀ : ℝ} {s : Set ℝ} (hs : IsCompact s) {Q : ℂ → Prop}
    (H : ∀ x ∈ s, ∀ᶠ z in 𝓝[S h] ((x : ℂ) + y₀ * I), Q z) :
    ∃ r > 0, ∀ z ∈ S h, z.re ∈ s → |z.im - y₀| < r → Q z :=
  by
  refine
    hs.induction_on (p := fun s => ∃ r > 0, ∀ z ∈ S h, z.re ∈ s → |z.im - y₀| < r → Q z)
      ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨r, hr, h1⟩; exact ⟨r, hr, fun z hz h2 h3 => h1 z hz (hst h2) h3⟩
  · rintro s t ⟨r, hr, h1⟩ ⟨r', hr', h2⟩
    refine ⟨min r r', lt_min hr hr', fun z hz h3 h4 => ?_⟩
    rcases h3 with h3 | h3
    · exact h1 z hz h3 (h4.trans_le (min_le_left _ _))
    · exact h2 z hz h3 (h4.trans_le (min_le_right _ _))
  · intro x hx
    obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 (H x hx)
    refine
      ⟨Metric.ball x (ε / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (by positivity)),
        ε / 2, by positivity, fun z hz h2 h3 => h1 ⟨?_, hz⟩⟩
    rw [mem_ball, dist_eq_norm]
    rw [mem_ball, Real.dist_eq] at h2
    refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
    have e1 : (z - ((x : ℂ) + y₀ * I)).re = z.re - x := by simp
    have e2 : (z - ((x : ℂ) + y₀ * I)).im = z.im - y₀ := by simp
    rw [e1, e2]; linarith

/-- A bounded harmonic function on the strip with values at most 1 and boundary values 0 on the
real line lies below `Im z / h`. -/
theorem im_le {h : ℝ} (hh : 0 < h) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (S h))
    (h1 : ∀ z ∈ S h, (f z).im ≤ 1)
    (h0 : ∀ x : ℝ, Tendsto (fun z => (f z).im) (𝓝[S h] x) (𝓝 0)) {z₀ : ℂ} (hz₀ : z₀ ∈ S h)
        : (f z₀).im ≤ z₀.im / h := by
  -- it suffices to bound a perturbation
  set b : ℂ → ℝ := fun z => Real.cosh (z.re / h) * Real.cos (z.im / h - 1 / 2) with hb
  have hcos : ∀ z ∈ S h, 1 / 2 ≤ Real.cos (z.im / h - 1 / 2) := by
    intro z hz
    have e1 : 0 < z.im / h := div_pos hz.1 hh
    have e2 : z.im / h < 1 := (div_lt_one hh).2 hz.2
    have := Real.one_sub_sq_div_two_le_cos (x := z.im / h - 1 / 2)
    nlinarith
  have hcosh : ∀ x : ℝ, |x| / 2 ≤ Real.cosh x := by
    intro x
    rw [← Real.cosh_abs, Real.cosh_eq]
    have := Real.add_one_le_exp |x|
    have := Real.exp_pos (-|x|)
    linarith
  have key : ∀ ε > 0, ∀ δ > 0, δ < 1 → (f z₀).im - z₀.im / h - ε * b z₀ ≤ δ := by
    intro ε hε δ hδ hδ1
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = |z₀.re| + 1 + 4 * h / ε := ⟨_, rfl⟩
    have hX0 : |z₀.re| < X := by rw [hX]; have : 0 < 4 * h / ε := by positivity
                                 linarith
    have hXp : 0 < X := (abs_nonneg _).trans_lt hX0
    obtain ⟨r, hr, hr1⟩ := tube (h := h) (y₀ := 0) (s := Icc (-X) X) isCompact_Icc (Q :=
        fun z => (f z).im < δ) fun x _ => by
      simpa using (h0 x).eventually_lt_const hδ
    obtain ⟨y₁, hy1, hy1'⟩ := exists_between (lt_min hr hz₀.1)
    obtain ⟨y₂, hy2, hy2'⟩ := exists_between (max_lt (show h * (1 - δ) < h by nlinarith) hz₀.2)
    rw [lt_min_iff] at hy1'
    rw [max_lt_iff] at hy2
    let R : Set ℂ := Ioo (-X) X ×ℂ Ioo y₁ y₂
    have hRc : closure R = Icc (-X) X ×ℂ Icc y₁ y₂ := by
      rw [closure_reProdIm, closure_Ioo (by linarith), closure_Ioo (by linarith [hy1'.2, hy2.2])]
    have hRS : closure R ⊆ S h := by
      rw [hRc]; rintro z ⟨_, h3⟩; exact ⟨hy1.trans_le h3.1, h3.2.trans_lt hy2'⟩
    let g : ℂ → ℂ := fun z => -I * f z + I * z / h - ε * Complex.cosh (z / h - I / 2)
    have hg : ∀ z, (g z).re = (f z).im - z.im / h - ε * b z := by
      intro z
      have e1 : z / h - I / 2 = ((z.re / h : ℝ) : ℂ) + ((z.im / h - 1 / 2 : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp
      have e2 : (Complex.cosh (z / h - I / 2)).re = b z := by
        rw [e1, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, hb]
        simp [← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
            ← Complex.ofReal_sin, -Complex.ofReal_div, -Complex.ofReal_sub]
      have e3 : (I * z / h).re = -(z.im / h) := by rw [Complex.div_ofReal_re]; simp [neg_div]
      simp only [g, Complex.sub_re, Complex.add_re, e3, Complex.re_ofReal_mul, e2]
      simp; ring
    have hgd : DifferentiableOn ℂ g (S h) := by
      refine ((hf.const_mul (-I)).add ?_).sub ?_ <;> fun_prop
    have hG : ‖cexp (g z₀)‖ ≤ Real.exp δ := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := R) (f := fun z => cexp (g
          z)) ?_ ?_ ?_ ?_
      · exact (Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _)
      · exact DifferentiableOn.diffContOnCl ((hgd.mono hRS).cexp)
      · intro z hz
        have hzc := frontier_subset_closure hz
        have hzS := hRS hzc
        rw [Complex.norm_exp, Real.exp_le_exp, hg]
        have hbn : 0 ≤ ε * b z := mul_nonneg hε.le (mul_nonneg (Real.cosh_pos _).le (by
            linarith [hcos z hzS]))
        have hzp : 0 < z.im / h := div_pos hzS.1 hh
        rw [hRc] at hzc
        have hzn : z ∉ R := by
          have : IsOpen R := isOpen_Ioo.reProdIm isOpen_Ioo
          rw [this.frontier_eq] at hz; exact hz.2
        by_cases c1 : z.im = y₁
        · have := hr1 z hzS hzc.1 (by rw [c1, sub_zero, abs_of_pos hy1]; exact hy1'.1)
          linarith
        by_cases c2 : z.im = y₂
        · have e1 : 1 - δ < z.im / h := by rw [lt_div_iff₀ hh, c2]; linarith [hy2.1]
          linarith [h1 z hzS]
        have c3 : |z.re| = X := by
          have h4 := hzc.1; have h5 := hzc.2
          simp only [mem_preimage, mem_Icc] at h4 h5
          by_contra hne
          have h6 : |z.re| < X := lt_of_le_of_ne (abs_le.2 h4) hne
          exact hzn ⟨abs_lt.1 h6, lt_of_le_of_ne h5.1 (Ne.symm c1), lt_of_le_of_ne h5.2 c2⟩
        have e1 := hcosh (z.re / h)
        rw [abs_div, c3, abs_of_pos hh] at e1
        have e2 : 2 / ε ≤ X / h / 2 := by
          have : 4 * h / ε ≤ X := by rw [hX]; linarith [abs_nonneg z₀.re]
          calc 2 / ε = (4 * h / ε) / h / 2 := by field_simp; norm_num
            _ ≤ _ := by gcongr
        have e3 : 1 ≤ ε * b z := by
          have h5 : 2 / ε * (1 / 2) ≤ b z := mul_le_mul (e2.trans e1) (hcos z hzS)
              (by norm_num) (Real.cosh_pos _).le
          calc (1 : ℝ) = ε * (2 / ε * (1 / 2)) := by field_simp
            _ ≤ _ := by gcongr
        linarith [h1 z hzS]
      · exact subset_closure ⟨abs_lt.1 hX0, hy1'.2, hy2.2⟩
    rw [Complex.norm_exp, Real.exp_le_exp, hg] at hG
    exact hG
  -- let the perturbation tend to zero
  have hb0 : 0 ≤ b z₀ := mul_nonneg (Real.cosh_pos _).le (by linarith [hcos z₀ hz₀])
  by_contra hcon
  push Not at hcon
  set d := (f z₀).im - z₀.im / h
  have hd : 0 < d := by simp only [d]; linarith
  have hd1 : d ≤ 1 := by have := h1 z₀ hz₀; have : 0 < z₀.im / h := div_pos hz₀.1 hh
                         simp only [d]; linarith
  have := key (d / (4 * (b z₀ + 1))) (by positivity) (d / 4) (by positivity) (by linarith)
  have h3 : d / (4 * (b z₀ + 1)) * b z₀ ≤ d / 4 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  change d - _ ≤ _ at this
  linarith

/-! ## 2. Pushing a metric down -/

/-- `P` is locally injective and holomorphic on the open set `V`, `Q` is a lift of `P` through
`g`. A Borel metric `σ` on `D ⊆ V`, for the usual area, goes to a metric `ρ` for the area
pulled back by `g`: the square root of the sum of the squares over the fibres of `Q`. The area
does not grow, and lengths do not shrink.
([Jas26a, end of the proof of Lemma 3.2]: "Pushing the density down to `S` by the square root of
the sum of its squares over the sheets".) -/
theorem push {V D W : Set ℂ} (hV : IsOpen V) {P Q g : ℂ → ℂ} (hP : DifferentiableOn ℂ P V)
    (hP' : ∀ z ∈ V, deriv P z ≠ 0)
    (hQ : ContinuousOn Q V) (hgQ : ∀ z ∈ V, g (Q z) = P z) (hg : ∀ w ∈ W, DifferentiableAt ℝ g w)
        (hg0 : ∀ w ∈ W, 0 ≤ (fderiv ℝ g w).det) (hD : MeasurableSet D) (hDV : D ⊆ V)
    (hW : MeasurableSet W) (hQW : MapsTo Q D W) {σ : ℂ → ℝ≥0∞} (hσ : Measurable σ) :
    ∃ ρ : ℂ → ℝ≥0∞, Measurable ρ ∧ ∫⁻ y, ρ y ^ 2 ∂(AN g W) ≤ ∫⁻ z in D, σ z ^ 2 ∧
      ∀ z ∈ D, σ z ≤ ρ (Q z) * ENNReal.ofReal ‖deriv P z‖ := by
  classical
  have hloc : ∀ x : V, ∃ N ∈ 𝓝 x, InjOn (fun y : V => P y) N := by
    rintro ⟨x, hx⟩
    have h1 := (hP.analyticAt (hV.mem_nhds hx)).hasStrictDerivAt.hasStrictFDerivAt_equiv (hP' x hx)
    refine ⟨Subtype.val ⁻¹' (h1.toOpenPartialHomeomorph P).source, ?_, ?_⟩
    · exact continuous_subtypeVal.continuousAt.preimage_mem_nhds ((h1.toOpenPartialHomeomorph
        P).open_source.mem_nhds h1.mem_toOpenPartialHomeomorph_source)
    · intro a ha b hb hab
      exact Subtype.ext ((h1.toOpenPartialHomeomorph P).injOn ha hb hab)
  have : PolishSpace V := hV.polishSpace
  obtain ⟨A', hA'm, hA'd, hA'u, hA'i⟩ := exists_pieces hloc
  let A : ℕ → Set ℂ := fun i => Subtype.val '' A' i ∩ D
  have hAm : ∀ i, MeasurableSet (A i) := fun i => ((MeasurableEmbedding.subtypeVal
      hV.measurableSet).measurableSet_image.2 (hA'm i)).inter hD
  have hAD : ∀ i, A i ⊆ D := fun i => inter_subset_right
  have hAV : ∀ i, A i ⊆ V := fun i => (hAD i).trans hDV
  have hAd : Pairwise (Disjoint on A) := fun i j hij => by
    refine (Disjoint.mono inter_subset_left inter_subset_left ?_ : Disjoint (A i) (A j))
    exact (disjoint_image_iff Subtype.val_injective).2 (hA'd hij)
  have hAu : ∀ z ∈ D, ∃ i, z ∈ A i := fun z hz => by
    have : (⟨z, hDV hz⟩ : V) ∈ ⋃ i, A' i := by rw [hA'u]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.1 this
    exact ⟨i, ⟨_, hi, rfl⟩, hz⟩
  have hPi : ∀ i, InjOn P (A i) := by
    rintro i _ ⟨⟨a, ha, rfl⟩, _⟩ _ ⟨⟨b, hb, rfl⟩, _⟩ hab
    exact congrArg _ (hA'i i ha hb hab)
  have hQi : ∀ i, InjOn Q (A i) := fun i a ha b hb hab => hPi i ha hb (by rw [← hgQ a (hAV i ha),
      ← hgQ b (hAV i hb), hab])
  let w : ℂ → ℝ≥0∞ := fun z => σ z ^ 2 / ENNReal.ofReal ‖deriv P z‖ ^ 2
  have hw : Measurable w := (hσ.pow_const 2).div (((measurable_deriv
      P).norm.ennreal_ofReal).pow_const 2)
  have hQe : ∀ i, MeasurableEmbedding ((A i).domRestrict Q) := fun i =>
      ContinuousOn.measurableEmbedding (hAm i) (hQ.mono (hAV i)) (hQi i)
  have hPe : ∀ i, MeasurableEmbedding ((A i).domRestrict P) := fun i =>
      ContinuousOn.measurableEmbedding (hAm i) (hP.continuousOn.mono (hAV i)) (hPi i)
  let r : ℕ → ℂ → ℝ≥0∞ := fun i => extend ((A i).domRestrict Q) (fun a => w a.val) 0
  let r' : ℕ → ℂ → ℝ≥0∞ := fun i => extend ((A i).domRestrict P) (fun a => w a.val) 0
  have hr : ∀ i, Measurable (r i) := fun i => (hQe i).measurable_extend (hw.comp
      measurable_subtypeVal) measurable_const
  have hrQ : ∀ i, ∀ z ∈ A i, r i (Q z) = w z := fun i z hz => (hQe i).injective.extend_apply (fun
      a : A i => w a.val) 0 ⟨z, hz⟩
  have hrP : ∀ i, ∀ z ∈ A i, r' i (P z) = w z := fun i z hz => (hPe i).injective.extend_apply (fun
      a : A i => w a.val) 0 ⟨z, hz⟩
  have hr0 : ∀ i, ∀ y ∉ Q '' A i, r i y = 0 := fun i y hy => extend_apply' _ _ _ fun ⟨a, ha⟩
      => hy ⟨a, a.property, ha⟩
  have hdm : Measurable fun y => ENNReal.ofReal (fderiv ℝ g y).det :=
      (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ g)).ennreal_ofReal
  have hint : ∀ i, ∫⁻ y, r i y ∂(AN g W) ≤ ∫⁻ z in A i, σ z ^ 2 := by
    intro i
    have hQm : MeasurableSet (Q '' A i) := by
      have := (hQe i).measurableSet_range
      rwa [range_domRestrict] at this
    have hgi : InjOn g (Q '' A i) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      rw [hgQ a (hAV i ha), hgQ b (hAV i hb)] at hab
      rw [hPi i ha hb hab]
    have hQW' : Q '' A i ⊆ W := by rintro _ ⟨a, ha, rfl⟩; exact hQW (hAD i ha)
    calc ∫⁻ y, r i y ∂(AN g W) = ∫⁻ y in W, ENNReal.ofReal (fderiv ℝ g y).det * r i y := by
          rw [AN, lintegral_withDensity_eq_lintegral_mul _ hdm (hr i)]; rfl
      _ = ∫⁻ y in Q '' A i, ENNReal.ofReal (fderiv ℝ g y).det * r i y := by
          rw [← lintegral_indicator hW, ← lintegral_indicator hQm]
          refine lintegral_congr fun y => ?_
          by_cases hy : y ∈ Q '' A i
          · rw [indicator_of_mem hy, indicator_of_mem (hQW' hy)]
          · rw [indicator_of_notMem hy]
            by_cases hy' : y ∈ W
            · rw [indicator_of_mem hy', hr0 i y hy, mul_zero]
            · rw [indicator_of_notMem hy']
      _ = ∫⁻ y in Q '' A i, ENNReal.ofReal |(fderiv ℝ g y).det| * r' i (g y) := by
          refine setLIntegral_congr_fun hQm ?_
          rintro _ ⟨a, ha, rfl⟩
          simp only
          rw [abs_of_nonneg (hg0 _ (hQW (hAD i ha))), hrQ i a ha, hgQ a (hAV i ha), hrP i a ha]
      _ = ∫⁻ y in g '' (Q '' A i), r' i y := (lintegral_image_eq_lintegral_abs_det_fderiv_mul
          volume hQm
          (fun y hy => (hg y (hQW' hy)).hasFDerivAt.hasFDerivWithinAt) hgi _).symm
      _ = ∫⁻ y in P '' A i, r' i y := by
          rw [image_image]
          exact congrArg (fun T => ∫⁻ y in T, r' i y) (image_congr fun a ha => hgQ a (hAV i ha))
      _ = ∫⁻ z in A i, ENNReal.ofReal |((ContinuousLinearMap.toSpanSingleton ℂ (deriv P
          z)).restrictScalars ℝ).det| * r' i (P z) :=
          lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hAm i)
            (fun z hz => ((hP.differentiableAt (hV.mem_nhds (hAV i
                hz))).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) (hPi i) _
      _ ≤ _ := by
          refine setLIntegral_mono (hσ.pow_const 2) fun z hz => ?_
          rw [Cyl.abs_det_smulRight, hrP i z hz, ENNReal.ofReal_pow (norm_nonneg _)]
          exact ENNReal.mul_div_le
  refine ⟨fun y => (∑' i, r i y) ^ (1 / 2 : ℝ), (Measurable.tsum hr).pow_const _, ?_,
      fun z hz => ?_⟩
  · have e1 : ∀ y, ((∑' i, r i y) ^ (1 / 2 : ℝ)) ^ 2 = ∑' i, r i y := fun y => by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    simp only [e1]
    rw [lintegral_tsum fun i => (hr i).aemeasurable]
    calc _ ≤ ∑' i, ∫⁻ z in A i, σ z ^ 2 := tsum_le_tsum hint
      _ = ∫⁻ z in ⋃ i, A i, σ z ^ 2 := (lintegral_iUnion hAm hAd _).symm
      _ ≤ _ := lintegral_mono_set (iUnion_subset hAD)
  · obtain ⟨i, hi⟩ := hAu z hz
    have h0 : ENNReal.ofReal ‖deriv P z‖ ≠ 0 := by simpa using hP' z (hDV hz)
    have h1 : σ z ^ 2 / ENNReal.ofReal ‖deriv P z‖ ^ 2 ≤ ∑' i, r i (Q z) := by
      exact (hrQ i z hi).symm.le.trans (le_tsum (fun i => r i (Q z)) i)
    have h2 : σ z / ENNReal.ofReal ‖deriv P z‖ ≤ (∑' i, r i (Q z)) ^ (1 / 2 : ℝ) := by
      calc _ = ((σ z / ENNReal.ofReal ‖deriv P z‖) ^ 2) ^ (1 / 2 : ℝ) :=
          by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
        _ ≤ _ := by gcongr; rwa [ENNReal.div_eq_inv_mul, mul_pow, ← ENNReal.inv_pow,
            ← ENNReal.div_eq_inv_mul]
    calc σ z = σ z / ENNReal.ofReal ‖deriv P z‖ * ENNReal.ofReal ‖deriv P z‖ :=
        (ENNReal.div_mul_cancel h0 ENNReal.ofReal_ne_top).symm
      _ ≤ _ := by gcongr

lemma rect_int {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) {h : ℂ → ℝ≥0∞}
    (hh : Measurable h) : ∫⁻ x in s, ∫⁻ y in t, h (x + y * I) = ∫⁻ z in s ×ℂ t, h z :=
  by
  have e : Measurable fun z : ℝ × ℝ => h (z.1 + z.2 * I) := hh.comp (by fun_prop)
  have h1 : s ×ℂ t = Complex.measurableEquivRealProd ⁻¹' (s ×ˢ t) := by ext z; rfl
  have h2 :=
    Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage (hs.prod ht) (s :=
      s ×ˢ t) e
  rw [← h1] at h2
  have h3 :
    ∀ z : ℂ,
      h
          ((Complex.measurableEquivRealProd z).1 +
            (Complex.measurableEquivRealProd z).2 * I) =
        h z :=
    fun z => congrArg h (Complex.re_add_im z)
  simp only [h3] at h2
  rw [h2, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ e.aemeasurable]

lemma vol_rect {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    volume (s ×ℂ t) = volume s * volume t :=
  by
  have h := rect_int hs ht (h := 1) measurable_one
  simpa [mul_comm] using h.symm

lemma infDist_div {H : ℝ} (hH : 0 < H) (x : ℝ) (C : Set ℝ) :
    infDist (x / H) ((· / H) '' C) = infDist x C / H :=
  by
  have := infDist_smul₀ H⁻¹ C x
  rw [Real.norm_of_nonneg (by positivity)] at this
  rw [div_eq_inv_mul (infDist x C), ← this, smul_eq_mul, ← div_eq_inv_mul]
  congr 1; ext y; simp only [mem_image, mem_smul_set, smul_eq_mul, div_eq_inv_mul]

/-- **Lemma 3.2, length, for the thin disks.** A `C¹` path in the strip from a height at most `η`
to a height at least `H - η`, whose end is within `η` of the vertical strip over `C`,
has length at least `H - 2 η` over the closed `H`-neighbourhood of `C`. This is `Walks.end_length`
for paths that do not reach the boundary of the strip. -/
theorem seg_length {H η c d : ℝ} (hη : 0 ≤ η) (hcd : c ≤ d) {C : Set ℝ} {φ φ' : ℝ → ℂ}
    (hd : ∀ y ∈ Icc c d, HasDerivAt φ (φ' y) y)
    (hc : ContinuousOn φ' (Icc c d)) (h0 : (φ c).im ≤ η) (h1 : H - η ≤ (φ d).im) (h2 : infDist (φ
        d).re C ≤ η) :
    ENNReal.ofReal (H - 2 * η) ≤ ∫⁻ y in Ioc c d ∩ {y | infDist (φ y).re C ≤ H}, ENNReal.ofReal
        ‖φ' y‖ := by
  classical
  have hre : ∀ y ∈ Icc c d, HasDerivAt (fun y => (φ y).re) (φ' y).re y := fun y hy =>
      reCLM.hasFDerivAt.comp_hasDerivAt y (hd y hy)
  have him : ∀ y ∈ Icc c d, HasDerivAt (fun y => (φ y).im) (φ' y).im y := fun y hy =>
      imCLM.hasFDerivAt.comp_hasDerivAt y (hd y hy)
  have hxc : ContinuousOn (fun y => (φ y).re) (Icc c d) := fun u hu => (hre u
      hu).continuousAt.continuousWithinAt
  have hdc : ContinuousOn (fun y => infDist (φ y).re C) (Icc c d) := (continuous_infDist_pt
      C).comp_continuousOn hxc
  by_cases hall : ∀ u ∈ Icc c d, infDist (φ u).re C ≤ H
  · calc _ ≤ ENNReal.ofReal |(φ d).im - (φ c).im| := ENNReal.ofReal_le_ofReal (le_trans (by
      linarith) (le_abs_self _))
      _ ≤ _ := Walks.ofReal_sub_le_lintegral hcd him (continuous_im.comp_continuousOn hc)
          fun u => abs_im_le_norm _
      _ ≤ _ := lintegral_mono_set (show Ioc c d ⊆ Ioc c d ∩ {y | infDist (φ y).re C ≤ H}
          from fun u hu => ⟨hu, hall u (Ioc_subset_Icc_self hu)⟩)
  · push Not at hall
    obtain ⟨u₀, hu₀, hu₀1⟩ := hall
    set E := {u ∈ Icc c d | H ≤ infDist (φ u).re C}
    have hEc : IsCompact E := by
      have : E = Icc c d ∩ (fun u => infDist (φ u).re C) ⁻¹' Ici H := rfl
      rw [this]
      exact isCompact_Icc.of_isClosed_subset (hdc.preimage_isClosed_of_isClosed isClosed_Icc
          isClosed_Ici) inter_subset_left
    obtain ⟨u, huE, hmax⟩ := hEc.exists_isGreatest ⟨u₀, hu₀, hu₀1.le⟩
    have h3 : H - η ≤ |(φ d).re - (φ u).re| := by
      have := infDist_le_infDist_add_dist (s := C) (x := (φ u).re) (y := (φ d).re)
      rw [dist_comm, Real.dist_eq] at this
      linarith [huE.2]
    have hsub : Icc u d ⊆ Icc c d := fun v hv => ⟨huE.1.1.trans hv.1, hv.2⟩
    have hs2 : Ioc u d ⊆ Ioc c d ∩ {y | infDist (φ y).re C ≤ H} := fun v hv => by
      refine ⟨⟨huE.1.1.trans_lt hv.1, hv.2⟩, ?_⟩
      by_contra hcon
      exact absurd (hmax ⟨⟨huE.1.1.trans hv.1.le, hv.2⟩, (not_le.1 hcon).le⟩) (not_le.2 hv.1)
    have h4 := Walks.ofReal_sub_le_lintegral (x := fun y => (φ y).re) (x' := fun y => (φ' y).re)
        (v := fun y => ‖φ' y‖) huE.1.2 (fun v hv => hre v (hsub hv))
      ((continuous_re.comp_continuousOn hc).mono hsub) fun u => abs_re_le_norm _
    exact ((ENNReal.ofReal_le_ofReal (by linarith)).trans h4).trans (lintegral_mono_set hs2)

/-- The limit case. -/
theorem strip_length {H : ℝ} {C : Set ℝ} {φ φ' : ℝ → ℂ}
    (hd : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (φ' y) y) (hc : ContinuousOn φ' (Ioo 0 1))
    (h0 : Tendsto (fun y => (φ y).im) (𝓝[>] 0) (𝓝 0))
    (h1 : Tendsto (fun y => (φ y).im) (𝓝[<] 1) (𝓝 H))
    (h2 : Tendsto (fun y => infDist (φ y).re C) (𝓝[<] 1) (𝓝 0)) :
    ENNReal.ofReal H ≤
      ∫⁻ y in Ioo (0 : ℝ) 1 ∩ {y | infDist (φ y).re C ≤ H}, ENNReal.ofReal ‖φ' y‖ :=
  by
  have key :
    ∀ η : ℝ,
      0 < η →
        ENNReal.ofReal (H - 2 * η) ≤
          ∫⁻ y in Ioo (0 : ℝ) 1 ∩ {y | infDist (φ y).re C ≤ H}, ENNReal.ofReal ‖φ' y‖ :=
    by
    intro η hη
    obtain ⟨c, hc1, hc2⟩ : ∃ c ∈ Ioo (0 : ℝ) (1 / 2), (φ c).im < η :=
      ((show ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioo (0 : ℝ) (1 / 2) from
              Ioo_mem_nhdsGT (by norm_num)).and
          (h0.eventually_lt_const hη)).exists
    obtain ⟨d, hd1, hd2, hd3⟩ :
      ∃ d ∈ Ioo (1 / 2 : ℝ) 1, H - η < (φ d).im ∧ infDist (φ d).re C < η :=
      ((show ∀ᶠ y in 𝓝[<] (1 : ℝ), y ∈ Ioo (1 / 2 : ℝ) 1 from
              Ioo_mem_nhdsLT (by norm_num)).and
          ((h1.eventually_const_lt (by linarith)).and (h2.eventually_lt_const hη))).exists
    have hsub : Icc c d ⊆ Ioo 0 1 := fun u hu => ⟨hc1.1.trans_le hu.1, hu.2.trans_lt hd1.2⟩
    refine
      (seg_length hη.le (by linarith [hc1.2, hd1.1]) (fun y hy => hd y (hsub hy))
            (hc.mono hsub) hc2.le hd2.le hd3.le).trans
        ?_
    exact lintegral_mono_set fun y hy => ⟨hsub (Ioc_subset_Icc_self hy.1), hy.2⟩
  refine
    le_of_tendsto (f := fun η : ℝ => ENNReal.ofReal (H - 2 * η)) (x := 𝓝[>] 0) ?_
      (eventually_mem_nhdsWithin.mono fun η hη => key η hη)
  have h3 : Continuous fun η : ℝ => ENNReal.ofReal (H - 2 * η) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  simpa using (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

/-! ## 3. The quadrilaterals `Q(I, J)` -/

/--
the full quadrilateral around a canonical rectangle of width `x`: a buffer of width 1 is added on
each side
-/
def Qd (x : ℝ) : Set ℂ :=
  Ioo (-1) (x + 1) ×ℂ Ioo 0 1

/-- the half turn of the rectangle -/
def rot (x : ℝ) (w : ℂ) : ℂ := x + I - w

lemma isOpen_Qd (x : ℝ) : IsOpen (Qd x) := isOpen_Ioo.reProdIm isOpen_Ioo

lemma Bx_sub_Qd (x : ℝ) : Bx x ⊆ Qd x := fun z hz =>
  ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩

lemma rot_mem {x : ℝ} {w : ℂ} (hw : w ∈ Qd x) : rot x w ∈ Qd x := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [rot] <;> linarith

lemma rot_rot (x : ℝ) (w : ℂ) : rot x (rot x w) = w := by simp [rot]

lemma rot_im (x : ℝ) (w : ℂ) : (rot x w).im = 1 - w.im := by simp [rot]

namespace Canon
variable {U : Set ℂ} {p : ℕ} [NeZero p] {K : ZMod p → Set ℂ} {lw : ZMod p → ℝ} {Cerr : ℝ}
  (D : Canon U K lw Cerr)

/-- initial end of an oriented horizontal arc -/
def src (α : Fin D.m × Bool) : ZMod p := if α.2 then D.hs α.1 else D.ht α.1

/-- final end of an oriented horizontal arc -/
def tgt (α : Fin D.m × Bool) : ZMod p := if α.2 then D.ht α.1 else D.hs α.1

/-- the reversed arc -/
def bar (α : Fin D.m × Bool) : Fin D.m × Bool := (α.1, !α.2)

@[simp] lemma bar_bar (α : Fin D.m × Bool) : D.bar (D.bar α) = α := by simp [bar]
@[simp]
lemma src_bar (α : Fin D.m × Bool) : D.src (D.bar α) = D.tgt α := by
  rcases α with ⟨a, _ | _⟩ <;> simp [bar, src, tgt]
@[simp]
lemma tgt_bar (α : Fin D.m × Bool) : D.tgt (D.bar α) = D.src α := by
  rcases α with ⟨a, _ | _⟩ <;> simp [bar, src, tgt]

/-- **The quadrilaterals behind the canonical rectangles**, [Kah06, 2.2, 2.3], [Jas26a, 2.3]. `P i
: S (h i) → U \ 𝒦` is the universal covering, normalized so that the ideal interval `I`
over the end `K i` is the real line and its stabilizer is generated by `z ↦ z + 1`. An oriented
horizontal arc `α` that starts at `K i` comes from a pair `(I, J)` with
`J = (lo, hi) + i h` on the upper line. The disk `S (h i)` with the horizontal sides `I`, `J` is
the quadrilateral `Q(I, J)`; `Φ α` is its uniformization by the rectangle of height 1, whose
width is `XH + 2` because the canonical rectangle arises from it by removing a buffer of width 1
on each side.

ACCEPTED: this is the definition of the canonical rectangles, with the continuity of Riemann maps
between Jordan domains at the boundary (Carathéodory) and of coverings at the ideal boundary.
A statement about the planar surface `U \ 𝒦`; no dynamics. -/
structure Quads (h : ZMod p → ℝ) (P : ZMod p → ℂ → ℂ) where
  /-- the uniformizations -/
  Φ : Fin D.m × Bool → ℂ → ℂ
  /-- left end of `J` -/
  lo : Fin D.m × Bool → ℝ
  /-- right end of `J` -/
  hi : Fin D.m × Bool → ℝ
  lt : ∀ α, lo α < hi α
  hol : ∀ α, DifferentiableOn ℂ (Φ α) (Qd (D.XH α.1))
  bij : ∀ α, BijOn (Φ α) (Qd (D.XH α.1)) (S (h (D.src α)))
  /-- the canonical rectangle is the middle part -/
  base : ∀ a, ∀ w ∈ Bx (D.XH a), P (D.hs a) (Φ (a, true) w) = D.qh a w
  /-- the two orientations give the same quadrilateral, up to the choice of the lift, turned by
  `π` -/
  turn : ∀ α, ∀ w ∈ Qd (D.XH α.1), P (D.tgt α) (Φ (D.bar α) (rot (D.XH α.1) w)) = P (D.src α)
      (Φ α w)
  /-- the lower side goes to `I` -/
  bot : ∀ α, ∀ x : ℝ, Tendsto (fun z => (invFunOn (Φ α) (Qd (D.XH α.1)) z).im) (𝓝[S (h (D.src α))]
      x) (𝓝 0)
  /-- the upper side goes to `J`, over which lies the end `K (tgt α)`: near an interior point of
  `J` the point is close to the ideal interval of the reversed arc -/
  top : ∀ α, ∀ x ∈ Ioo (lo α) (hi α), Tendsto (fun z => (Φ (D.bar α) (rot (D.XH α.1)
      (invFunOn (Φ α) (Qd (D.XH α.1)) z))).im)
    (𝓝[S (h (D.src α))] (x + h (D.src α) * I)) (𝓝 0)
  /-- the rest of the upper line goes to the upper line: the conformal map between the strips of
  `α` and of the reversed arc takes `J` ONTO the ideal interval of the reversed arc, so it
  takes interior points of the complement of `J` to the other boundary line -/
  out : ∀ α, ∀ x, x ∉ Icc (lo α) (hi α) → Tendsto (fun z => (Φ (D.bar α) (rot (D.XH α.1)
      (invFunOn (Φ α) (Qd (D.XH α.1)) z))).im)
    (𝓝[S (h (D.src α))] (x + h (D.src α) * I)) (𝓝 (h (D.tgt α)))
  /-- vertical lines start on `I` -/
  leaf_start : ∀ α, ∀ x ∈ Ioo (-1) (D.XH α.1 + 1), Tendsto (fun y : ℝ => (Φ α (x + y * I)).im)
      (𝓝[>] 0) (𝓝 0)
  /-- and end on `J` -/
  leaf_end : ∀ α, ∀ x ∈ Ioo (-1) (D.XH α.1 + 1), Tendsto (fun y : ℝ => (Φ α (x + y * I)).im) (𝓝[<]
      1) (𝓝 (h (D.src α))) ∧
    Tendsto (fun y : ℝ => infDist (Φ α (x + y * I)).re (Ioo (lo α) (hi α))) (𝓝[<] 1) (𝓝 0)
  /-- distinct oriented arcs that start at `K i`, and distinct translates of one, have disjoint
  ideal intervals -/
  disj : ∀ α β, D.src α = D.src β → ∀ n : ℤ, (α ≠ β ∨ n ≠ 0) → Disjoint (Ioo (lo α) (hi α))
      (Ioo (lo β + n) (hi β + n))

end Canon

namespace Canon.Quads
variable {U : Set ℂ} {p : ℕ} [NeZero p] {K : ZMod p → Set ℂ} {lw : ZMod p → ℝ} {Cerr : ℝ}
  {D : Canon U K lw Cerr} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} (E : D.Quads h P)

/-- rectangle coordinates on the strip -/
def Ψ (α : Fin D.m × Bool) : ℂ → ℂ := invFunOn (E.Φ α) (Qd (D.XH α.1))

/--
the isomorphism of universal coverings that takes the ideal interval of the reversed arc to `J`
-/
def M (α : Fin D.m × Bool) (z : ℂ) : ℂ :=
  E.Φ α (rot (D.XH α.1) (E.Ψ (D.bar α) z))

/-- its inverse -/
def M' (α : Fin D.m × Bool) (z : ℂ) : ℂ := E.Φ (D.bar α) (rot (D.XH α.1) (E.Ψ α z))

variable (α : Fin D.m × Bool)

lemma Ψ_mem {z : ℂ} (hz : z ∈ S (h (D.src α))) : E.Ψ α z ∈ Qd (D.XH α.1) :=
  invFunOn_mem ((E.bij α).surjOn hz)
lemma Φ_Ψ {z : ℂ} (hz : z ∈ S (h (D.src α))) : E.Φ α (E.Ψ α z) = z :=
  invFunOn_eq ((E.bij α).surjOn hz)
lemma Ψ_Φ {w : ℂ} (hw : w ∈ Qd (D.XH α.1)) : E.Ψ α (E.Φ α w) = w :=
  (E.bij α).injOn.leftInvOn_invFunOn hw

lemma M_mem {z : ℂ} (hz : z ∈ S (h (D.tgt α))) : E.M α z ∈ S (h (D.src α)) :=
  (E.bij α).mapsTo (rot_mem (E.Ψ_mem (D.bar α) (by rwa [D.src_bar])))

lemma M'_mem {z : ℂ} (hz : z ∈ S (h (D.src α))) : E.M' α z ∈ S (h (D.tgt α)) := by
  rw [← D.src_bar]; exact (E.bij (D.bar α)).mapsTo (rot_mem (E.Ψ_mem α hz))

lemma M'_M {z : ℂ} (hz : z ∈ S (h (D.tgt α))) : E.M' α (E.M α z) = z := by
  have hz' : z ∈ S (h (D.src (D.bar α))) := by rwa [D.src_bar]
  rw [M', M, E.Ψ_Φ α (rot_mem (E.Ψ_mem (D.bar α) hz')), rot_rot, E.Φ_Ψ (D.bar α) hz']

lemma M_M' {z : ℂ} (hz : z ∈ S (h (D.src α))) : E.M α (E.M' α z) = z :=
  by
  have h1 : E.Ψ (D.bar α) (E.M' α z) = rot (D.XH α.1) (E.Ψ α z) :=
    E.Ψ_Φ (D.bar α) (rot_mem (E.Ψ_mem α hz))
  rw [M, h1, rot_rot, E.Φ_Ψ α hz]

lemma P_M {z : ℂ} (hz : z ∈ S (h (D.tgt α))) : P (D.src α) (E.M α z) = P (D.tgt α) z :=
  by
  have hz' : z ∈ S (h (D.src (D.bar α))) := by rwa [D.src_bar]
  have := E.turn α _ (rot_mem (E.Ψ_mem (D.bar α) hz'))
  have h1 : E.Φ (D.bar α) (rot (D.XH α.1) (rot (D.XH α.1) (E.Ψ (D.bar α) z))) = z := by
    rw [rot_rot, E.Φ_Ψ (D.bar α) hz']
  exact (this.symm.trans (congrArg _ h1))

lemma P_M' {z : ℂ} (hz : z ∈ S (h (D.src α))) : P (D.tgt α) (E.M' α z) = P (D.src α) z := by
  rw [← E.P_M α (E.M'_mem α hz), E.M_M' α hz]

lemma hol_Ψ : DifferentiableOn ℂ (E.Ψ α) (S (h (D.src α))) := fun w hw =>
  by
  have hz := E.Ψ_mem α hw
  have hs : HasStrictDerivAt (E.Φ α) (deriv (E.Φ α) (E.Ψ α w)) (E.Ψ α w) :=
    ((E.hol α).analyticAt ((isOpen_Qd _).mem_nhds hz)).hasStrictDerivAt
  have h1 :=
    hs.to_local_left_inverse
      (Koebe.deriv_ne_zero_of_injOn (isOpen_Qd _) (E.hol α) (E.bij α).injOn hz) (g := E.Ψ α)
      (by filter_upwards [(isOpen_Qd _).mem_nhds hz] with z hz using E.Ψ_Φ α hz)
  rw [E.Φ_Ψ α hw] at h1
  exact h1.hasDerivAt.differentiableAt.differentiableWithinAt

lemma cont_M : ContinuousOn (E.M α) (S (h (D.tgt α))) :=
  by
  refine
    (E.hol α).continuousOn.comp (t := Qd (D.XH α.1)) ?_ fun z hz =>
      rot_mem (E.Ψ_mem (D.bar α) (by rwa [D.src_bar]))
  have := (E.hol_Ψ (D.bar α)).continuousOn
  rw [D.src_bar] at this
  exact continuousOn_const.sub this

lemma cont_M' : ContinuousOn (E.M' α) (S (h (D.src α))) :=
  by
  refine
    (E.hol (D.bar α)).continuousOn.comp (t := Qd (D.XH α.1)) ?_ fun z hz =>
      rot_mem (E.Ψ_mem α hz)
  exact continuousOn_const.sub (E.hol_Ψ α).continuousOn

/-- In rectangle coordinates a point is not higher than in the strip. -/
lemma im_Ψ_le {z : ℂ} (hz : z ∈ S (h (D.src α))) : (E.Ψ α z).im ≤ z.im / h (D.src α) :=
  im_le (hz.1.trans hz.2) (E.hol_Ψ α) (fun _ hz => (E.Ψ_mem α hz).2.2.le) (E.bot α) hz

/-- The same at the other end. -/
lemma one_sub_im_Ψ_le {z : ℂ} (hz : z ∈ S (h (D.src α))) :
    1 - (E.Ψ α z).im ≤ (E.M' α z).im / h (D.tgt α) :=
  by
  have h1 := E.M'_mem α hz
  rw [← D.src_bar] at h1
  have h2 := E.im_Ψ_le (D.bar α) h1
  have h3 : E.Ψ (D.bar α) (E.M' α z) = rot (D.XH α.1) (E.Ψ α z) :=
    E.Ψ_Φ (D.bar α) (rot_mem (E.Ψ_mem α hz))
  rwa [h3, rot_im, D.src_bar] at h2

/-- Vertical lines are long over the neighbourhood of `J`. -/
lemma leaf_len {x : ℝ} (hx : x ∈ Ioo (-1) (D.XH α.1 + 1)) :
    ENNReal.ofReal (h (D.src α)) ≤
      ∫⁻ y in
        Ioo (0 : ℝ) 1 ∩
          {y | infDist (E.Φ α (x + y * I)).re (Ioo (E.lo α) (E.hi α)) ≤ h (D.src α)},
        ENNReal.ofReal ‖deriv (E.Φ α) (x + y * I)‖ :=
  by
  have hQo := isOpen_Qd (D.XH α.1)
  have hmem : ∀ y ∈ Ioo (0 : ℝ) 1, ((x : ℂ) + y * I) ∈ Qd (D.XH α.1) := fun y hy =>
    ⟨by simpa using hx, by simpa using hy⟩
  have hd :
    ∀ y ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ => E.Φ α (x + y * I)) (deriv (E.Φ α) (x + y * I) * I) y :=
    fun y hy => leaf_deriv ((E.hol α).differentiableAt (hQo.mem_nhds (hmem y hy)))
  have hc : ContinuousOn (fun y : ℝ => deriv (E.Φ α) (x + y * I) * I) (Ioo 0 1) :=
    (((E.hol α).deriv hQo).continuousOn.comp (by fun_prop) hmem).mul continuousOn_const
  have h1 :=
    strip_length hd hc (E.leaf_start α x hx) (E.leaf_end α x hx).1 (E.leaf_end α x hx).2
  have e1 : ∀ y : ℝ, ‖deriv (E.Φ α) (x + y * I) * I‖ = ‖deriv (E.Φ α) (x + y * I)‖ :=
    fun y => by rw [norm_mul, Complex.norm_I, mul_one]
  simp only [e1] at h1
  exact h1

/-- `|J| ≥ XH · h`: the ideal interval is at least as long as the canonical weight ([Jas26a, proof
of Lemma 3.2]: "so `u_j + 2 ≤ l_j + 2`"). -/
theorem len_J (hh : 0 < h (D.src α)) : D.XH α.1 * h (D.src α) ≤ E.hi α - E.lo α := by
  classical
  set H := h (D.src α)
  set X := D.XH α.1
  have hX : 0 ≤ X := D.rh.nonneg _
  set J := Ioo (E.lo α) (E.hi α)
  have hJne : J.Nonempty := nonempty_Ioo.2 (E.lt α)
  let N : Set ℂ := {z | infDist z.re J ≤ H}
  have hN : MeasurableSet N := (isClosed_le ((continuous_infDist_pt J).comp continuous_re)
      continuous_const).measurableSet
  let G : ℂ → ℂ := deriv (E.Φ α)
  have hQo := isOpen_Qd X
  have hGc : ContinuousOn G (Qd X) := ((E.hol α).deriv hQo).continuousOn
  have hQm : MeasurableSet (Qd X) := hQo.measurableSet
  -- a measurable version of `Φ`
  let F : ℂ → ℂ := (Qd X).piecewise (E.Φ α) 0
  have hF : Measurable F := (E.hol α).continuousOn.measurable_piecewise continuousOn_const hQm
  have hFe : ∀ w ∈ Qd X, F w = E.Φ α w := fun w hw => piecewise_eq_of_mem _ _ _ hw
  let f : ℂ → ℝ≥0∞ := (F ⁻¹' N).indicator fun w => ENNReal.ofReal ‖G w‖
  have hf : Measurable f := (measurable_deriv _).norm.ennreal_ofReal.indicator (hF hN)
  have hlen : ∀ x ∈ Ioo (-1) (X + 1), ENNReal.ofReal H ≤ ∫⁻ y in Ioo (0 : ℝ) 1, f (x + y * I) := by
    intro x hx
    have hmem : ∀ y ∈ Ioo (0 : ℝ) 1, ((x : ℂ) + y * I) ∈ Qd X := fun y hy => ⟨by simpa using hx,
        by simpa using hy⟩
    refine (E.leaf_len α hx).trans ?_
    have hm : MeasurableSet {y : ℝ | F (x + y * I) ∈ N} := (hF.comp (by fun_prop : Measurable fun
        y : ℝ => (x : ℂ) + y * I)) hN
    have e1 : Ioo (0 : ℝ) 1 ∩ {y | infDist (E.Φ α (x + y * I)).re J ≤ H} = {y : ℝ | F (x + y * I)
        ∈ N} ∩ Ioo (0 : ℝ) 1 := by
      ext y; rw [inter_comm {y : ℝ | F (x + y * I) ∈ N}]; refine and_congr_right fun hy => ?_
      change _ ↔ F (x + y * I) ∈ N
      rw [hFe _ (hmem y hy)]; rfl
    rw [e1, ← setLIntegral_indicator hm]
    refine lintegral_mono fun y => le_of_eq ?_
    simp only [f, indicator, mem_preimage, mem_ofPred_eq]; rfl
  have hI : ENNReal.ofReal (X + 2) * ENNReal.ofReal H ≤ ∫⁻ z in Qd X, f z := by
    rw [Qd, ← rect_int measurableSet_Ioo measurableSet_Ioo hf]
    calc _ = ∫⁻ _ in Ioo (-1) (X + 1), ENNReal.ofReal H :=
        by rw [setLIntegral_const, Real.volume_Ioo, mul_comm]; congr 2; ring
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioo hlen
  have hvol : volume (Qd X) = ENNReal.ofReal (X + 2) := by
    rw [Qd, vol_rect measurableSet_Ioo measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo]; simp;
        ring_nf
  have hsq : ∫⁻ z in Qd X, f z ^ 2 ≤ ENNReal.ofReal ((E.hi α - E.lo α + 2 * H) * H) := by
    have hd : ∀ z ∈ Qd X, HasFDerivWithinAt (E.Φ α) ((ContinuousLinearMap.toSpanSingleton ℂ (G
        z)).restrictScalars ℝ) (Qd X) z := fun z hz =>
      (((E.hol α).differentiableAt (hQo.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars
          ℝ).hasFDerivWithinAt
    calc _ = ∫⁻ z in Qd X, ENNReal.ofReal |((ContinuousLinearMap.toSpanSingleton ℂ (G
        z)).restrictScalars ℝ).det| * N.indicator 1 (E.Φ α z) := by
          refine setLIntegral_congr_fun hQm fun z hz => ?_
          simp only [f, indicator, mem_preimage, hFe z hz, Cyl.abs_det_smulRight]
          split_ifs <;> simp [ENNReal.ofReal_pow]
      _ = ∫⁻ z in E.Φ α '' Qd X, N.indicator 1 z :=
          (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hQm hd (E.bij α).injOn _).symm
      _ = volume (N ∩ S H) := by rw [(E.bij α).image_eq, setLIntegral_indicator hN]; simp [H]
      _ ≤ volume (Icc (E.lo α - H) (E.hi α + H) ×ℂ Ioo 0 H) := by
          refine measure_mono fun z hz => ⟨?_, hz.2⟩
          have h1 : infDist z.re J ≤ H := hz.1
          constructor
          · refine le_of_not_gt fun h2 => ?_
            have : E.lo α - z.re ≤ infDist z.re J := (le_infDist hJne).2 fun c hc => by
              rw [Real.dist_eq, abs_sub_comm]; exact (sub_le_sub_right hc.1.le _).trans
                  (le_abs_self _)
            linarith
          · refine le_of_not_gt fun h2 => ?_
            have : z.re - E.hi α ≤ infDist z.re J := (le_infDist hJne).2 fun c hc => by
              rw [Real.dist_eq]; exact (sub_le_sub_left hc.2.le _).trans (le_abs_self _)
            linarith
      _ = _ := by
          rw [vol_rect measurableSet_Icc measurableSet_Ioo, Real.volume_Icc, Real.volume_Ioo,
              sub_zero, ← ENNReal.ofReal_mul (by linarith [E.lt α])]
          congr 2; ring
  have hCS := Walks.sq_lintegral_mul_le (volume.restrict (Qd X)) hf (measurable_const (a :=
      (1 : ℝ≥0∞)))
  simp only [mul_one, one_pow, lintegral_const, Measure.restrict_apply_univ, one_mul, hvol] at hCS
  have h1 := (pow_le_pow_left hI 2).trans (hCS.trans (mul_le_mul_left hsq _))
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_pow (by positivity), ←
      ENNReal.ofReal_mul (by nlinarith [E.lt α]),
    ENNReal.ofReal_le_ofReal_iff (by
      have := E.lt α
      have : 0 ≤ E.hi α - E.lo α + 2 * H := by linarith
      positivity)] at h1
  have h2 : (X + 2) * H * ((X + 2) * H) ≤ (E.hi α - E.lo α + 2 * H) * ((X + 2) * H) := by
    nlinarith
  have h3 := le_of_mul_le_mul_right h2 (by positivity)
  linarith

end Canon.Quads

end MLC.Surf
