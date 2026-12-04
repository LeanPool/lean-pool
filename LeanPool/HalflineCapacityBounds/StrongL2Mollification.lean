/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Normed.Module.Convex

/-! StrongL2 Mollification for the accepted finite-energy statements. -/

@[expose] public section


noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology Convolution ENNReal NNReal
namespace CXS6105f.DirichletCore

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩

/-- Complex L² with respect to Lebesgue measure on the real line. -/
abbrev FullL2 := Lp ℂ 2 (volume : Measure ℝ)

/-- Translate a full-line L² class by y, with representative x ↦ U(x − y). -/
def l2Translate (U : FullL2) (y : ℝ) : FullL2 := DomAddAct.mk (-y) +ᵥ U

lemma l2Translate_ae (U : FullL2) (y : ℝ) :
    (fun x => l2Translate U y x) =ᵐ[volume] (fun x => U (x-y)) := by
  simpa [l2Translate, sub_eq_neg_add] using DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk (-y)) U

lemma l2Translate_norm (U : FullL2) (y : ℝ) : ‖l2Translate U y‖ = ‖U‖ := by
  exact DomAddAct.norm_vadd_Lp _ _

lemma l2Translate_continuous (U : FullL2) : Continuous (l2Translate U) := by
  unfold l2Translate
  fun_prop

lemma fullL2_norm_sq (U : FullL2) : ‖U‖ ^ 2 = ∫ x, ‖U x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

lemma l2Translate_error_sq (U : FullL2) (y : ℝ) :
    (∫ x, ‖U (x-y) - U x‖ ^ 2) = ‖l2Translate U y - U‖ ^ 2 := by
  rw [fullL2_norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (l2Translate U y) U, l2Translate_ae U y] with x h₁ h₂
  simp only [Pi.sub_apply] at h₁
  rw [h₁, h₂]

lemma sq_norm_integral_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : ℝ → ℂ} (hm : AEStronglyMeasurable f ν)
    (hsq : Integrable (fun y => ‖f y‖ ^ 2) ν) :
    ‖∫ y, f y ∂ν‖ ^ 2 ≤ ∫ y, ‖f y‖ ^ 2 ∂ν := by
  have hf : Integrable f ν := ((memLp_two_iff_integrable_sq_norm hm).2 hsq).integrable (by norm_num)
  exact ((convexOn_univ_norm : ConvexOn ℝ univ (norm : ℂ → ℝ)).pow
    (fun x _ => norm_nonneg x) 2).map_integral_le
      (continuous_norm.pow 2).continuousOn isClosed_univ
      (Eventually.of_forall (fun _ => mem_univ _)) hf hsq

/-- Fubini and Jensen bound the true pointwise average by the averaged square integral. -/
lemma average_memLp_sq_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : ℝ × ℝ → ℂ} (hm : StronglyMeasurable f)
    (hsq : Integrable (fun p => ‖f p‖ ^ 2) (volume.prod ν)) :
    MemLp (fun x => ∫ y, f (x,y) ∂ν) 2 volume ∧
    (∫ x, ‖∫ y, f (x,y) ∂ν‖ ^ 2) ≤ ∫ y, ∫ x, ‖f (x,y)‖ ^ 2 ∂volume ∂ν := by
  have havg : AEStronglyMeasurable (fun x => ∫ y, f (x,y) ∂ν) volume :=
    hm.aestronglyMeasurable.integral_prod_right'
  have hbound : ∀ᵐ x ∂volume,
      ‖∫ y, f (x,y) ∂ν‖ ^ 2 ≤ ∫ y, ‖f (x,y)‖ ^ 2 ∂ν := by
    filter_upwards [hsq.prod_right_ae] with x hx
    exact sq_norm_integral_le
      (hm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable hx
  have hi : Integrable (fun x => ‖∫ y, f (x,y) ∂ν‖ ^ 2) volume :=
    hsq.integral_prod_left.mono' (havg.norm.pow 2)
      (by
        filter_upwards [hbound] with x hx
        simpa only [Real.norm_eq_abs, abs_pow, abs_norm] using hx)
  refine ⟨(memLp_two_iff_integrable_sq_norm havg).2 hi, ?_⟩
  exact (integral_mono_ae hi hsq.integral_prod_left hbound).trans_eq
    (integral_integral_swap hsq)

lemma l2Translate_error_integrable (U : FullL2) (y : ℝ) :
    Integrable (fun x => ‖U (x-y) - U x‖ ^ 2) volume := by
  have hm : MemLp (fun x => U (x-y) - U x) 2 volume :=
    ((Lp.memLp (l2Translate U y)).ae_eq (l2Translate_ae U y)).sub (Lp.memLp U)
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm

lemma l2_average_error {ν : Measure ℝ} [IsProbabilityMeasure ν] (U : FullL2) :
    MemLp (fun x => (∫ y, U (x-y) ∂ν) - U x) 2 volume ∧
    (∫ x, ‖(∫ y, U (x-y) ∂ν) - U x‖ ^ 2) ≤
      ∫ y, ‖l2Translate U y - U‖ ^ 2 ∂ν := by
  have hm : StronglyMeasurable (fun p : ℝ × ℝ => U (p.1-p.2) - U p.1) :=
    ((Lp.stronglyMeasurable U).comp_measurable (measurable_fst.sub measurable_snd)).sub
      ((Lp.stronglyMeasurable U).comp_measurable measurable_fst)
  have hrow : Integrable (fun y => ∫ x, ‖U (x-y) - U x‖ ^ 2) ν := by
    simp_rw [l2Translate_error_sq]
    apply (integrable_const ((2 * ‖U‖) ^ 2)).mono'
      ((l2Translate_continuous U).sub continuous_const |>.norm.pow 2).aestronglyMeasurable
    filter_upwards [] with y
    simp only [Pi.pow_apply, Pi.sub_apply, Real.norm_eq_abs, abs_pow, abs_norm]
    have hb : ‖l2Translate U y - U‖ ≤ 2 * ‖U‖ := by
      calc ‖l2Translate U y - U‖ ≤ ‖l2Translate U y‖ + ‖U‖ := norm_sub_le _ _
        _ = 2 * ‖U‖ := by rw [l2Translate_norm]; ring
    nlinarith [norm_nonneg (l2Translate U y - U), norm_nonneg U]
  have hsq : Integrable (fun p : ℝ × ℝ => ‖U (p.1-p.2) - U p.1‖ ^ 2) (volume.prod ν) := by
    apply (integrable_prod_iff' (hm.norm.pow 2).aestronglyMeasurable).2
    refine ⟨Eventually.of_forall (l2Translate_error_integrable U), ?_⟩
    simpa only [Pi.pow_apply, Pi.sub_apply, Real.norm_eq_abs, abs_pow, abs_norm] using hrow
  have hcol : ∀ᵐ x ∂volume, Integrable (fun y => U (x-y) - U x) ν := by
    filter_upwards [hsq.prod_right_ae] with x hx
    exact ((memLp_two_iff_integrable_sq_norm
      (hm.comp_measurable
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable).2 hx).integrable
        (by norm_num)
  have heq : (fun x => ∫ y, U (x-y) - U x ∂ν) =ᵐ[volume]
      (fun x => (∫ y, U (x-y) ∂ν) - U x) := by
    filter_upwards [hcol] with x hx
    have hu : Integrable (fun y => U (x-y)) ν := by
      convert hx.add (integrable_const (U x)) using 1
      ext y
      simp only [Pi.add_apply, sub_add_cancel]
    simp only [integral_sub hu (integrable_const (U x)), integral_const, probReal_univ, one_smul]
  obtain ⟨hmem, hle⟩ := average_memLp_sq_le hm hsq
  refine ⟨hmem.ae_eq heq, ?_⟩
  have hs : (∫ x, ‖∫ y, U (x-y) - U x ∂ν‖ ^ 2) =
      ∫ x, ‖(∫ y, U (x-y) ∂ν) - U x‖ ^ 2 := by
    exact integral_congr_ae (heq.fun_comp (fun z : ℂ => ‖z‖ ^ 2))
  rw [← hs]
  simpa only [l2Translate_error_sq] using hle

/-- The probability measure with density given by the normalized smooth bump. -/
def bumpProbability (φ : ContDiffBump (0 : ℝ)) : Measure ℝ :=
  volume.withDensity (fun y => ENNReal.ofReal (φ.normed volume y))

instance bumpProbability_probability (φ : ContDiffBump (0 : ℝ)) :
    IsProbabilityMeasure (bumpProbability φ) where
  measure_univ := by
    rw [bumpProbability, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed
        (Eventually.of_forall φ.nonneg_normed), φ.integral_normed]
    simp

lemma bumpProbability_integral (φ : ContDiffBump (0 : ℝ)) (H : ℝ → ℂ) (x : ℝ) :
    (∫ y, H (x-y) ∂bumpProbability φ) =
      (φ.normed volume ⋆[lsmul ℝ ℝ, volume] H) x := by
  rw [bumpProbability, integral_withDensity_eq_integral_toReal_smul
    φ.continuous_normed.measurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (φ.nonneg_normed _), convolution_def, lsmul_apply]

lemma bumpProbability_ae_support (φ : ContDiffBump (0 : ℝ)) :
    ∀ᵐ y ∂bumpProbability φ, y ∈ Metric.ball 0 φ.rOut := by
  rw [bumpProbability, ae_withDensity_iff φ.continuous_normed.measurable.ennreal_ofReal]
  filter_upwards [] with y hy
  have hy' : φ.normed volume y ≠ 0 := by
    intro hz
    apply hy
    simp only [hz, ENNReal.ofReal_zero]
  exact φ.support_normed_eq (μ := volume) ▸ hy'

/-- Normalized bump convolution of every complex full-line L2 function is genuinely L2. -/
theorem bump_convolution_memLp (φ : ContDiffBump (0 : ℝ)) (U : FullL2) :
    MemLp (φ.normed volume ⋆[lsmul ℝ ℝ, volume] (fun x => U x)) 2 volume := by
  have he : MemLp
      (fun x => (φ.normed volume ⋆[lsmul ℝ ℝ, volume] (fun x => U x)) x - U x) 2 volume := by
    simpa only [bumpProbability_integral] using (l2_average_error (ν := bumpProbability φ) U).1
  convert he.add (Lp.memLp U) using 1
  ext x
  simp only [Pi.add_apply, sub_add_cancel]

/-- The full-line L² class of the normalized bump convolved with U. -/
def bumpMollifiedL2 (φ : ContDiffBump (0 : ℝ)) (U : FullL2) : FullL2 :=
  (bump_convolution_memLp φ U).toLp _

lemma bumpMollifiedL2_ae (φ : ContDiffBump (0 : ℝ)) (U : FullL2) :
    (fun x => bumpMollifiedL2 φ U x) =ᵐ[volume]
      φ.normed volume ⋆[lsmul ℝ ℝ, volume] (fun x => U x) :=
  (bump_convolution_memLp φ U).coeFn_toLp

/-- Actual L2 error is bounded by the average squared error of translations. -/
theorem bumpMollifiedL2_error_sq_le (φ : ContDiffBump (0 : ℝ)) (U : FullL2) :
    ‖bumpMollifiedL2 φ U - U‖ ^ 2 ≤
      ∫ y, ‖l2Translate U y - U‖ ^ 2 ∂bumpProbability φ := by
  rw [fullL2_norm_sq]
  have he : (fun x => ‖(bumpMollifiedL2 φ U - U) x‖ ^ 2) =ᵐ[volume]
      (fun x => ‖(φ.normed volume ⋆[lsmul ℝ ℝ, volume] (fun x => U x)) x - U x‖ ^ 2) := by
    filter_upwards [Lp.coeFn_sub (bumpMollifiedL2 φ U) U, bumpMollifiedL2_ae φ U] with x hx hx'
    simp only [Pi.sub_apply] at hx
    rw [hx, hx']
  rw [integral_congr_ae he]
  simpa only [bumpProbability_integral] using (l2_average_error (ν := bumpProbability φ) U).2

/-- Genuine strong L2 convergence for normalized bump convolutions as support shrinks.
No almost-everywhere convergence or desired norm-limit premise is used. -/
theorem bumpMollifiedL2_tendsto {ι : Type*} {l : Filter ι}
    (φ : ι → ContDiffBump (0 : ℝ)) (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0))
    (U : FullL2) : Tendsto (fun i => bumpMollifiedL2 (φ i) U) l (𝓝 U) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht : Tendsto (fun y => ‖l2Translate U y - U‖) (𝓝 0) (𝓝 0) := by
    have hz : l2Translate U 0 = U := by simp [l2Translate]
    simpa only [hz, sub_self, norm_zero] using
      ((l2Translate_continuous U).tendsto 0).sub (tendsto_const_nhds (x := U)) |>.norm
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1
    (ht.eventually (gt_mem_nhds (show 0 < ε/2 by positivity)))
  filter_upwards [hφ.eventually (gt_mem_nhds hδ)] with i hi
  have hb : ∀ᵐ y ∂bumpProbability (φ i), ‖l2Translate U y - U‖ ^ 2 ≤ (ε/2) ^ 2 := by
    filter_upwards [bumpProbability_ae_support (φ i)] with y hy
    have hyδ : dist y 0 < δ := (Metric.mem_ball.1 hy).trans hi
    have hnorm : ‖l2Translate U y - U‖ < ε/2 := hnear hyδ
    nlinarith [norm_nonneg (l2Translate U y - U)]
  have havg : (∫ y, ‖l2Translate U y - U‖ ^ 2 ∂bumpProbability (φ i)) ≤ (ε/2) ^ 2 := by
    have h := integral_mono_of_nonneg
      (Eventually.of_forall (fun y => sq_nonneg ‖l2Translate U y - U‖))
      (integrable_const ((ε/2) ^ 2)) hb
    simpa only [integral_const, probReal_univ, one_smul] using h
  rw [dist_eq_norm]
  have hsq := (bumpMollifiedL2_error_sq_le (φ i) U).trans havg
  nlinarith [norm_nonneg (bumpMollifiedL2 (φ i) U - U)]

/-- A.e. replacement of the input preserves the actual convolution at EVERY point. -/
lemma bump_convolution_eq_toLp (φ : ContDiffBump (0 : ℝ))
    {H : ℝ → ℂ} (hH : MemLp H 2 volume) :
    φ.normed volume ⋆[lsmul ℝ ℝ, volume] H =
      φ.normed volume ⋆[lsmul ℝ ℝ, volume] (fun x => hH.toLp H x) := by
  exact convolution_congr (lsmul ℝ ℝ) (EventuallyEq.rfl) hH.coeFn_toLp.symm

/-- Literal-function interface: positive/compact support representatives are retained. -/
theorem bump_convolution_memLp_fun (φ : ContDiffBump (0 : ℝ))
    {H : ℝ → ℂ} (hH : MemLp H 2 volume) :
    MemLp (φ.normed volume ⋆[lsmul ℝ ℝ, volume] H) 2 volume := by
  rw [bump_convolution_eq_toLp φ hH]
  exact bump_convolution_memLp φ (hH.toLp H)

/-- The full-line L² class of the normalized bump convolved with an L² function. -/
def bumpMollifiedL2Fun (φ : ContDiffBump (0 : ℝ))
    {H : ℝ → ℂ} (hH : MemLp H 2 volume) : FullL2 :=
  (bump_convolution_memLp_fun φ hH).toLp _

lemma bumpMollifiedL2Fun_ae (φ : ContDiffBump (0 : ℝ))
    {H : ℝ → ℂ} (hH : MemLp H 2 volume) :
    (fun x => bumpMollifiedL2Fun φ hH x) =ᵐ[volume]
      φ.normed volume ⋆[lsmul ℝ ℝ, volume] H :=
  (bump_convolution_memLp_fun φ hH).coeFn_toLp

lemma bumpMollifiedL2Fun_eq (φ : ContDiffBump (0 : ℝ))
    {H : ℝ → ℂ} (hH : MemLp H 2 volume) :
    bumpMollifiedL2Fun φ hH = bumpMollifiedL2 φ (hH.toLp H) := by
  apply Lp.ext
  filter_upwards [bumpMollifiedL2Fun_ae φ hH, bumpMollifiedL2_ae φ (hH.toLp H)] with x hx hy
  rw [hx, hy, bump_convolution_eq_toLp φ hH]

/-- Literal U or V can be supplied directly. Strong L2 convergence is proved. -/
theorem bumpMollifiedL2Fun_tendsto {ι : Type*} {l : Filter ι}
    (φ : ι → ContDiffBump (0 : ℝ)) (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0))
    {H : ℝ → ℂ} (hH : MemLp H 2 volume) :
    Tendsto (fun i => bumpMollifiedL2Fun (φ i) hH) l (𝓝 (hH.toLp H)) := by
  simpa only [bumpMollifiedL2Fun_eq] using bumpMollifiedL2_tendsto φ hφ (hH.toLp H)

/-- Explicit norm form of the strong convergence conclusion. -/
theorem bumpMollifiedL2Fun_norm_error_tendsto {ι : Type*} {l : Filter ι}
    (φ : ι → ContDiffBump (0 : ℝ)) (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0))
    {H : ℝ → ℂ} (hH : MemLp H 2 volume) :
    Tendsto (fun i => ‖bumpMollifiedL2Fun (φ i) hH - hH.toLp H‖) l (𝓝 0) := by
  simpa only [sub_self, norm_zero] using
    (bumpMollifiedL2Fun_tendsto φ hφ hH).sub
      (tendsto_const_nhds (x := hH.toLp H)) |>.norm

/-- Both members of a weak pair converge for the SAME normalized bump family. -/
theorem bumpMollifiedL2Fun_pair_tendsto {ι : Type*} {l : Filter ι}
    (φ : ι → ContDiffBump (0 : ℝ)) (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0))
    {U V : ℝ → ℂ} (hU : MemLp U 2 volume) (hV : MemLp V 2 volume) :
    Tendsto (fun i => (bumpMollifiedL2Fun (φ i) hU, bumpMollifiedL2Fun (φ i) hV))
      l (𝓝 (hU.toLp U, hV.toLp V)) :=
  (bumpMollifiedL2Fun_tendsto φ hφ hU).prodMk_nhds
    (bumpMollifiedL2Fun_tendsto φ hφ hV)

end CXS6105f.DirichletCore
