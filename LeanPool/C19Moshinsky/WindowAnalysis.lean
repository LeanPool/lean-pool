/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Moshinsky.Moving

/-! # Observation-independent damping and spectral tails -/

@[expose] public section

open Complex MeasureTheory Filter Set
open scoped Topology Interval

namespace Moshinsky
noncomputable section

private theorem spectralParameter_ne_zero {t : ℝ} (ht : 0 < t) (d : ℝ) :
    spectralParameter d t ≠ 0 := by
  intro hz
  have hi := congrArg Complex.im hz
  simp [spectralParameter, Complex.mul_im, ht.ne'] at hi

private theorem gaussianScale_continuousAt_parameter {t : ℝ} (ht : 0 < t) (d : ℝ) :
    ContinuousAt gaussianScale (spectralParameter d t) := by
  have hb := spectralParameter_ne_zero ht d
  have hbn : ((d : ℂ) - I * (t : ℂ)) ≠ 0 := hb
  have him : ((Real.pi : ℂ) / spectralParameter d t).im ≠ 0 := by
    rw [Complex.div_im]
    simp [spectralParameter, Complex.mul_im, Real.pi_ne_zero, ht.ne',
      hbn]
  have hbase : ContinuousAt (fun b : ℂ => (Real.pi : ℂ) / b) (spectralParameter d t) :=
    continuousAt_const.div continuousAt_id hb
  have hroot := Complex.continuousAt_cpow_const_of_re_pos (Or.inr him)
    (by norm_num [Complex.div_re, Complex.normSq_ofNat] : 0 < (1 / 2 : ℂ).re)
  exact (hroot.comp hbase).const_mul _

private theorem continuousAt_joint_kernel (q : ℝ × (ℝ × ℝ)) (ht : 0 < q.2.1) :
    ContinuousAt (fun z : ℝ × (ℝ × ℝ) =>
      gaussianKernel (spectralParameter z.1 z.2.1) z.2.2) q := by
  have hb : Continuous (fun z : ℝ × (ℝ × ℝ) => spectralParameter z.1 z.2.1) := by
    unfold spectralParameter
    fun_prop
  have hz : Continuous (fun z : ℝ × (ℝ × ℝ) => -((z.2.2 : ℝ) : ℂ)^2) := by fun_prop
  have hprod : Continuous (fun z : ℝ × (ℝ × ℝ) => (4 : ℂ) * spectralParameter z.1 z.2.1) :=
    continuous_const.mul hb
  have hquot := hz.continuousAt.div hprod.continuousAt
    (mul_ne_zero (by norm_num) (spectralParameter_ne_zero ht q.1))
  have ha : ContinuousAt (fun z : ℝ × (ℝ × ℝ) =>
      gaussianScale (spectralParameter z.1 z.2.1)) q :=
    (gaussianScale_continuousAt_parameter ht q.1).comp
      (f := fun z : ℝ × (ℝ × ℝ) => spectralParameter z.1 z.2.1) (x := q) hb.continuousAt
  have he : ContinuousAt (fun z : ℝ × (ℝ × ℝ) =>
      exp (-((z.2.2 : ℝ) : ℂ)^2 / (4 * spectralParameter z.1 z.2.1))) q :=
    Complex.continuous_exp.continuousAt.comp (x := q) hquot
  exact ha.mul he

private theorem damping_uniform_kernel {t₀ T B : ℝ} (ht₀ : 0 < t₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ d : ℝ, 0 ≤ d → d < δ →
      ∀ t ∈ Icc t₀ T, ∀ z : ℝ, |z| ≤ B →
        ‖gaussianKernel (spectralParameter d t) z - fresnelKernel t z‖ < ε := by
  let K : Set (ℝ × (ℝ × ℝ)) := Icc 0 1 ×ˢ (Icc t₀ T ×ˢ Icc (-B) B)
  let F (q : ℝ × (ℝ × ℝ)) := gaussianKernel (spectralParameter q.1 q.2.1) q.2.2
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hF : ContinuousOn F K := fun q hq =>
    (continuousAt_joint_kernel q (ht₀.trans_le hq.2.1.1)).continuousWithinAt
  obtain ⟨δ, hδ, hb⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hF) ε hε
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, ?_⟩
  intro d hd hdl t ht z hz
  have hz' := abs_le.mp hz
  have hOne : d ≤ 1 := (hdl.trans_le (min_le_left _ _)).le
  have hdist : dist (d, (t, z)) (0, (t, z)) < δ := by
    simpa [Prod.dist_eq, Real.dist_eq, abs_of_nonneg hd] using
      And.intro (hdl.trans_le (min_le_right _ _)) hδ
  have hm := hb (d, (t,z)) ⟨⟨hd,hOne⟩, ht, hz'⟩
    (0, (t,z)) ⟨⟨le_rfl,zero_le_one⟩, ht, hz'⟩ hdist
  rw [dist_eq_norm] at hm
  change ‖gaussianKernel (spectralParameter d t) z -
    gaussianKernel (spectralParameter 0 t) z‖ < ε at hm
  have h0 : spectralParameter 0 t = imaginaryParameter t := by
    simp [spectralParameter, imaginaryParameter, neg_mul]
  rwa [h0, gaussianKernel_eq_fresnel (ht₀.trans_le ht.1)] at hm

/-- A single positive damping threshold controls the entire finite aperture
observation window. The lower time bound avoids the initial singularity. -/
theorem aperture_damping_uniform {t₀ T width X : ℝ} (ht₀ : 0 < t₀) (hw : 0 ≤ width)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ d : ℝ, 0 < d → d < δ →
      ∀ t ∈ Icc t₀ T, ∀ x : ℝ, |x| ≤ X →
        ‖dampedAperture d t width x - apertureProfile t width x‖ < ε := by
  let e := ε / (width + 1)
  have he : 0 < e := div_pos hε (by positivity)
  obtain ⟨δ,hδ,hK⟩ := damping_uniform_kernel (T := T) (B := X + width) ht₀ he
  refine ⟨δ,hδ,fun d hd hds t ht x hx => ?_⟩
  rw [dampedAperture_eq_integral_kernel hd hw]
  unfold apertureProfile
  simp_rw [spectralKernel_eq_gaussian hd]
  have hG (b : ℂ) : Continuous (fun y : ℝ => gaussianKernel b (x + y)) := by
    unfold gaussianKernel
    fun_prop
  have hF : Continuous (fun y : ℝ => fresnelKernel t (x + y)) := by
    simp_rw [← gaussianKernel_eq_fresnel (ht₀.trans_le ht.1)]
    exact hG _
  rw [← intervalIntegral.integral_sub ((hG _).intervalIntegrable _ _) (hF.intervalIntegrable _ _)]
  have hb : ∀ y ∈ Ι (0 : ℝ) width,
      ‖gaussianKernel (spectralParameter d t) (x + y) - fresnelKernel t (x + y)‖ ≤ e := by
    rw [uIoc_of_le hw]
    intro y hy
    exact (hK d hd.le hds t ht _ ((abs_add_le ..).trans
      (add_le_add hx (by rw [abs_of_nonneg hy.1.le]; exact hy.2)))).le
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero, abs_of_nonneg hw] at hI
  exact hI.trans_lt (by dsimp [e]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith)

theorem moving_damping_uniform {t₀ T width X : ℝ} (ht₀ : 0 < t₀) (hw : 0 ≤ width)
    (p : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ d : ℝ, 0 < d → d < δ →
      ∀ t ∈ Icc t₀ T, ∀ x : ℝ, |x| ≤ X →
        ‖dampedMovingAperture d p t width x - movingAperture p t width x‖ < ε := by
  obtain ⟨δ,hδ,h⟩ := aperture_damping_uniform
    (T := T) (X := X+2 * T*|p|) ht₀ hw hε
  refine ⟨δ,hδ,fun d hd hds t ht x hx => ?_⟩
  have htpos := ht₀.trans_le ht.1
  rw [dampedMovingAperture_translation, movingAperture_translation htpos, ← mul_sub,
    norm_mul, incidentPhase_norm, one_mul]
  apply h d hd hds t ht
  unfold frontCoordinate
  refine (show |x - 2 * t*p| ≤ |x| + |2 * t*p| by
    simpa using abs_sub_le x 0 (2 * t*p)).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos htpos]
  exact add_le_add hx (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht.2 (by norm_num)) (abs_nonneg p))

theorem integrable_movingDensity {d width : ℝ} (hd : 0 < d) (hw : 0 ≤ width) (p : ℝ) :
    Integrable (movingDensity d width p) := by
  unfold movingDensity
  exact (spectralDensity_integrable hw hd).comp_add_right p

/-- No time or detector location enters this Fourier tail tolerance. -/
theorem spectral_tail_uniform {A : ℝ → ℂ} (hc : Continuous A) (hA : Integrable A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ t x : ℝ,
      ‖(∫ k in (-R)..R, A k * oscillator t x k) - ∫ k : ℝ, A k * oscillator t x k‖ < ε := by
  let U (R : ℝ) := Ioc (-R) R
  have hlim := intervalIntegral_tendsto_integral hA.norm tendsto_neg_atTop_atBot tendsto_id
  have hc₀ : Tendsto (fun R : ℝ => ∫ k in (U R)ᶜ, ‖A k‖) atTop (𝓝 0) := by
    have hm := (tendsto_const_nhds (x := ∫ k : ℝ, ‖A k‖)).sub hlim
    rw [sub_self] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    change ((∫ k : ℝ, ‖A k‖) - ∫ k in (-R)..R, ‖A k‖) = ∫ k in (U R)ᶜ, ‖A k‖
    rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    rw [← integral_add_compl (μ := volume) (s := U R) measurableSet_Ioc hA.norm,
      add_sub_cancel_left]
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp (hc₀.eventually (Iio_mem_nhds hε))
  let R := max 1 R₀
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨R,hR,fun t x => ?_⟩
  let f (k : ℝ) := A k * oscillator t x k
  have hf : Integrable f := hA.norm.mono' (hc.mul (continuous_oscillator t x)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun k => by unfold f; rw [norm_mul, oscillator_norm, mul_one])
  have hRW : (∫ k in (-R)..R, f k) = ∫ k in U R, f k :=
    intervalIntegral.integral_of_le (by linarith)
  change ‖(∫ k in (-R)..R, f k) - ∫ k : ℝ, f k‖ < ε
  rw [hRW, ← integral_add_compl (μ := volume) (s := U R) measurableSet_Ioc hf]
  rw [show (∫ k in U R, f k) - ((∫ k in U R, f k) + (∫ k in (U R)ᶜ, f k)) =
    -(∫ k in (U R)ᶜ, f k) by abel, norm_neg]
  calc
    _ ≤ ∫ k in (U R)ᶜ, ‖f k‖ := norm_integral_le_integral_norm _
    _ = ∫ k in (U R)ᶜ, ‖A k‖ := by simp [f, oscillator_norm]
    _ < ε := hR₀ R (le_max_right _ _)

end
end Moshinsky
