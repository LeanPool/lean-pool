/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Strong

/-! # Strong convergence of Euclidean mollification for Hilbert-valued L² functions -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal ContDiff
namespace LiYau.Book.Sobolev
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
omit [NormedSpace ℝ F] in
lemma norm_integral_sq {g : Lp F 2 (volume : Measure E)} (h : ⇑g =ᵐ[volume] f) :
    (∫ t, ‖f t‖^2) = ‖g‖^2 := by
  have hn := (Lp.memLp g).norm
  have he : ⇑(hn.toLp _) =ᵐ[volume] (fun t => ‖f t‖) :=
    hn.coeFn_toLp.trans (h.mono fun _ hx => congrArg norm hx)
  rw [(FormData.sq_L2 _ he).2,Lp.norm_toLp,eLpNorm_norm _
    (Lp.memLp g).aestronglyMeasurable,Lp.norm_def]

omit [NormedSpace ℝ F] in
lemma translation_continuous (hf : MemLp f 2 volume) :
    Continuous (fun s : E => ∫ t, ‖f (t-s) - f t‖^2) := by
  let T : E → C(E,E) := fun s => ⟨fun t => t-s,by fun_prop⟩
  have ht : Continuous T := ContinuousMap.continuous_of_continuous_uncurry T
    (show Continuous (fun q : E × E => q.2-q.1) by fun_prop)
  have mp (s : E) : MeasurePreserving (T s) volume volume :=
    measurePreserving_sub_right volume s
  let g := hf.toLp f
  have hc := (continuous_const (y := g)).compMeasurePreservingLp ht mp (by simp)
  have he (s : E) :
      (∫ t, ‖f (t-s)-f t‖^2) = ‖Lp.compMeasurePreserving _ (mp s) g - g‖^2 := by
    apply norm_integral_sq
    refine (Lp.coeFn_sub _ _).trans ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving g (mp s),hf.coeFn_toLp,
      (mp s).quasiMeasurePreserving.ae hf.coeFn_toLp] with t h h' h''
    exact congrArg₂ (· - ·) (h.trans h'') h'
  simp_rw [he]
  exact (hc.sub continuous_const).norm.pow 2

lemma weighted_square {η : E → ℝ} (hn : ∀ s, 0 ≤ η s)
    (hi : Integrable η volume) (h1 : ∫ s, η s = 1)
    (hw : Integrable (fun s => η s • f s) volume)
    (hs : Integrable (fun s => η s * ‖f s‖ ^ 2) volume) :
    ‖∫ s, η s • f s‖^2 ≤ ∫ s, η s * ‖f s‖^2 := by
  let a := ‖∫ s, η s • f s‖
  have h := integral_mono (hw.norm.const_mul (2*a)) ((hi.mul_const (a^2)).add hs)
    (fun s => by
      dsimp only [Pi.add_apply]
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hn s)]
      linarith only [mul_nonneg (hn s) (sq_nonneg (a-‖f s‖))])
  rw [integral_const_mul,integral_add' (hi.mul_const _) hs,integral_mul_const,h1] at h
  have h' := mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm
    (μ := volume) (fun s => η s • f s)) (show 0 ≤ 2*a by unfold a; positivity)
  unfold a at *
  linarith

variable (B : ℕ → ContDiffBump (0 : E))

/-- A compactly supported smooth bump normalized by its volume integral. -/
def bumpFn (B : ℕ → ContDiffBump (0 : E)) (n : ℕ) := (B n).normed volume

/-- Convolve a vector-valued function with a scalar mollifier on Euclidean space. -/
def average (f : E → F) (η : E → ℝ) : E → F :=
  convolution f η (ContinuousLinearMap.lsmul ℝ ℝ).flip volume

variable {η : E → ℝ}
lemma average_eq (t : E) : average f η t = ∫ s, η (t-s) • f s := rfl

lemma average_smooth (hf : MemLp f 2 volume) (hk : HasCompactSupport η)
    (hη : ContDiff ℝ ∞ η) : ContDiff ℝ ∞ (average f η) :=
  hk.contDiff_convolution_right _ (hf.locallyIntegrable (by norm_num)) hη

omit [NormedSpace ℝ F] in
private lemma error_integrable (hf : MemLp f 2 volume) (n : ℕ) :
    Integrable (fun q : E × E => bumpFn B n q.2 * ‖f (q.1-q.2) - f q.1‖^2)
      ((volume : Measure E).prod volume) := by
  have hc : Continuous (bumpFn B n) := (show ContDiff ℝ ∞ (bumpFn B n) from
    (B n).contDiff_normed).continuous
  have hm := hf.aestronglyMeasurable
  apply (integrable_prod_iff' ((hc.comp continuous_snd).aestronglyMeasurable.mul
    (((hm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume)).sub
      (hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).norm.pow 2))).mpr
  constructor
  · refine Eventually.of_forall fun s => ?_
    have ht : MemLp (fun t => f (t-s) - f t) 2 volume :=
      (hf.comp_measurePreserving (measurePreserving_sub_right volume s)).sub hf
    exact (FormData.square_int ht).const_mul (bumpFn B n s)
  · have hh := (hc.mul (translation_continuous hf)).integrable_of_hasCompactSupport
      (μ := volume) (HasCompactSupport.mul_right (show HasCompactSupport (bumpFn B n)
        from (B n).hasCompactSupport_normed))
    refine hh.congr (Eventually.of_forall fun s => ?_)
    dsimp only [Pi.mul_apply,Function.comp_apply]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    exact (Real.norm_of_nonneg (mul_nonneg ((B n).nonneg_normed _) (sq_nonneg _))).symm

variable [CompleteSpace F]

lemma average_error (hf : MemLp f 2 volume) (n : ℕ) :
    Integrable (fun t => ‖average f (bumpFn B n) t - f t‖^2) volume ∧
    (∫ t, ‖average f (bumpFn B n) t - f t‖^2) ≤
      ∫ s, bumpFn B n s * ∫ t, ‖f (t-s) - f t‖^2 := by
  let g := fun t s => bumpFn B n s * ‖f (t-s) - f t‖^2
  have hi : Integrable (Function.uncurry g) ((volume : Measure E).prod volume) :=
    error_integrable B hf n
  have hk : HasCompactSupport (bumpFn B n) := (B n).hasCompactSupport_normed
  have hc : ContDiff ℝ ∞ (bumpFn B n) := (B n).contDiff_normed
  have h1 : ∫ s, bumpFn B n s = 1 := (B n).integral_normed
  have hm : Integrable (bumpFn B n) volume := (B n).integrable_normed
  have hb : ∀ᵐ t ∂(volume : Measure E),
      ‖average f (bumpFn B n) t - f t‖^2 ≤ ∫ s, g t s := by
    filter_upwards [hi.prod_right_ae] with t ht
    have hu : Integrable (fun s => bumpFn B n s • f (t-s)) volume :=
      hk.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hc.continuous
        (hf.locallyIntegrable (by norm_num)) t
    have hv := hm.smul_const (f t)
    have he : average f (bumpFn B n) t - f t = ∫ s, bumpFn B n s • (f (t-s)-f t) := by
      simp only [smul_sub]
      rw [integral_sub hu hv,integral_smul_const,h1,one_smul,average,convolution_flip]
      rfl
    rw [he]
    exact weighted_square (f := fun s => f (t-s)-f t) (B n).nonneg_normed hm h1
      (by simp only [smul_sub]; exact hu.sub hv) ht
  have hint := hi.integral_prod_left
  have hh : Integrable (fun t => ‖average f (bumpFn B n) t - f t‖^2) volume :=
    hint.mono_nonneg (((average_smooth hf hk hc).continuous.aestronglyMeasurable.sub
      hf.aestronglyMeasurable).norm.pow 2) (Eventually.of_forall fun _ => sq_nonneg _) hb
  refine ⟨hh,(integral_mono_ae hh hint hb).trans_eq ?_⟩
  change (∫ t, ∫ s, g t s) = _
  rw [integral_integral_swap hi]
  exact integral_congr_ae (Eventually.of_forall fun s => integral_const_mul _ _)

theorem average_L2 (radius_limit : Tendsto (fun n => (B n).rOut) atTop (𝓝 0))
  (hf : MemLp f 2 volume) :
    Tendsto (fun n => ∫ t, ‖average f (bumpFn B n) t - f t‖^2) atTop (𝓝 0) := by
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
    zero_sub,neg_neg,bumpFn] using (average_error B hf n).2

theorem average_mem (hf : MemLp f 2 volume) (n : ℕ) :
    MemLp (average f (bumpFn B n)) 2 volume := by
  have a : Continuous (average f (bumpFn B n)) :=
    (average_smooth hf (B n).hasCompactSupport_normed (B n).contDiff_normed).continuous
  have b : MemLp (average f (bumpFn B n) - f) 2 volume :=
    (memLp_two_iff_integrable_sq_norm (a.aestronglyMeasurable.sub hf.aestronglyMeasurable)).mpr
      (average_error B hf n).1
  simpa using b.add hf

theorem average_limit (l : Tendsto (fun n => (B n).rOut) atTop (𝓝 0)) (hf : MemLp f 2 volume) :
    Tendsto (fun n => (average_mem B hf n).toLp _) atTop (𝓝 (hf.toLp _)) := by
  have h : Tendsto (fun n => ‖(average_mem B hf n).toLp _ - hf.toLp _‖^2) atTop (𝓝 0) := by
    apply (average_L2 B l hf).congr'
    filter_upwards with n
    exact norm_integral_sq ((Lp.coeFn_sub _ _).trans
      (((average_mem B hf n).coeFn_toLp).sub hf.coeFn_toLp))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.sqrt_sq (norm_nonneg _)] using h.sqrt

end
end LiYau.Book.Sobolev
