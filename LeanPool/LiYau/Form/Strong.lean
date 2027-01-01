/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Translation

/-! # Strong convergence in L² of time with values in the form domain -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace LiYau.FormData

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}

omit [NormedSpace ℝ F] in
omit [NormedSpace ℝ F] in
lemma square_int {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → F}
    (hg : MemLp g 2 μ) : Integrable (fun t => ‖g t‖^2) μ :=
  MemLp.integrable_norm_pow (p := 2) (by simpa using hg) (by decide)

omit [NormedSpace ℝ F] in
private lemma error_integrable (hf : MemLp f 2 volume) (n : ℕ) :
    Integrable (fun q : ℝ × ℝ => kernel n q.2 * ‖f (q.1-q.2) - f q.1‖^2)
      ((volume : Measure ℝ).prod volume) := by
  have hc : Continuous (kernel n) := (show ContDiff ℝ ∞ (kernel n) from
    (bump n).contDiff_normed).continuous
  have hm := hf.aestronglyMeasurable
  apply (integrable_prod_iff' ((hc.comp continuous_snd).aestronglyMeasurable.mul
    (((hm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume)).sub
      (hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).norm.pow 2))).mpr
  constructor
  · refine Eventually.of_forall fun s => ?_
    have ht : MemLp (fun t => f (t-s) - f t) 2 volume :=
      (hf.comp_measurePreserving (measurePreserving_sub_right volume s)).sub hf
    exact (square_int ht).const_mul (kernel n s)
  · have hh := (hc.mul (translation_continuous hf)).integrable_of_hasCompactSupport
      (μ := volume) (HasCompactSupport.mul_right (show HasCompactSupport (kernel n)
        from (bump n).hasCompactSupport_normed))
    refine hh.congr (Eventually.of_forall fun s => ?_)
    dsimp only [Pi.mul_apply,Function.comp_apply]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    exact (Real.norm_of_nonneg (mul_nonneg ((bump n).nonneg_normed _) (sq_nonneg _))).symm

variable [CompleteSpace F]

lemma smoothTime_error (hf : MemLp f 2 volume) (n : ℕ) :
    Integrable (fun t => ‖smoothTime f (kernel n) t - f t‖^2) volume ∧
    (∫ t, ‖smoothTime f (kernel n) t - f t‖^2) ≤
      ∫ s, kernel n s * ∫ t, ‖f (t-s) - f t‖^2 := by
  let g := fun t s => kernel n s * ‖f (t-s) - f t‖^2
  have hi : Integrable (Function.uncurry g) ((volume : Measure ℝ).prod volume) :=
    error_integrable hf n
  have hk : HasCompactSupport (kernel n) := (bump n).hasCompactSupport_normed
  have hc : ContDiff ℝ ∞ (kernel n) := (bump n).contDiff_normed
  have h1 : ∫ s, kernel n s = 1 := (bump n).integral_normed
  have hm : Integrable (kernel n) volume := (bump n).integrable_normed
  have hb : ∀ᵐ t ∂(volume : Measure ℝ),
      ‖smoothTime f (kernel n) t - f t‖^2 ≤ ∫ s, g t s := by
    filter_upwards [hi.prod_right_ae] with t ht
    have hu : Integrable (fun s => kernel n s • f (t-s)) volume :=
      hk.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hc.continuous
        (hf.locallyIntegrable (by norm_num)) t
    have hv := hm.smul_const (f t)
    have he : smoothTime f (kernel n) t - f t = ∫ s, kernel n s • (f (t-s)-f t) := by
      simp only [smul_sub]
      rw [integral_sub hu hv,integral_smul_const,h1,one_smul,smoothTime,convolution_flip]
      rfl
    rw [he]
    exact weighted_square (f := fun s => f (t-s)-f t) (bump n).nonneg_normed hm h1
      (by simp only [smul_sub]; exact hu.sub hv) ht
  have hint := hi.integral_prod_left
  have hh : Integrable (fun t => ‖smoothTime f (kernel n) t - f t‖^2) volume :=
    hint.mono_nonneg (((smoothTime_smooth hf hk hc).continuous.aestronglyMeasurable.sub
      hf.aestronglyMeasurable).norm.pow 2) (Eventually.of_forall fun _ => sq_nonneg _) hb
  refine ⟨hh,(integral_mono_ae hh hint hb).trans_eq ?_⟩
  change (∫ t, ∫ s, g t s) = _
  rw [integral_integral_swap hi]
  exact integral_congr_ae (Eventually.of_forall fun s => integral_const_mul _ _)

theorem smoothTime_L2 (hf : MemLp f 2 volume) :
    Tendsto (fun n => ∫ t, ‖smoothTime f (kernel n) t - f t‖^2) atTop (𝓝 0) := by
  have h := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
    radius_limit ((translation_continuous hf).comp continuous_neg) 0
  simp only [Function.comp_apply,neg_zero,sub_zero,sub_self,norm_zero,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,integral_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
  intro n
  dsimp only
  rw [convolution_def]
  simpa only [ContinuousLinearMap.lsmul_apply,smul_eq_mul,Function.comp_apply,
    zero_sub,neg_neg,kernel] using (smoothTime_error hf n).2

end LiYau.FormData
