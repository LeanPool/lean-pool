/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187CoordinateSlicing
public import LeanPool.C187.C187WeakLine
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! Distributional derivatives recover absolutely continuous coordinate lines. -/

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ContDiff Interval Topology

namespace C187

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]

omit [BorelSpace E] in
private theorem integrable_restricted_box {g : E × ℝ → ℝ} (hg : LocallyIntegrable g volume)
    {K : Set E} (hK : IsCompact K) (a b : ℝ) :
    Integrable g ((volume.restrict K).prod (volume.restrict (Ioc a b))) := by
  rw [Measure.prod_restrict]
  exact (hg.integrableOn_isCompact (hK.prod isCompact_Icc)).mono_set
    (prod_mono_right Ioc_subset_Icc_self)

private theorem integrable_transverse {g : E × ℝ → ℝ} (hg : LocallyIntegrable g volume)
    {φ : E → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) (a b : ℝ) :
    Integrable (fun z => φ z.1 * g z) (volume.prod (volume.restrict (Ioc a b))) := by
  have hloc : LocallyIntegrable (fun z : E × ℝ => φ z.1 * g z) volume :=
    hg.continuous_mul (hφ.comp continuous_fst)
  have hbox := integrable_restricted_box hloc hc a b
  rw [Measure.prod_restrict] at hbox
  have hmeas : MeasurableSet (tsupport φ ×ˢ Ioc a b) :=
    (isClosed_tsupport φ).measurableSet.prod measurableSet_Ioc
  have hb : IntegrableOn (fun z : E × ℝ => φ z.1 * g z) (tsupport φ ×ˢ Ioc a b) volume := hbox
  rw [← Measure.restrict_univ (μ := (volume : Measure E)), Measure.prod_restrict]
  change IntegrableOn (fun z : E × ℝ => φ z.1 * g z) (univ ×ˢ Ioc a b) volume
  apply (integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Ioc)).mp
  convert (integrable_indicator_iff hmeas).mpr hb using 1
  ext z
  by_cases ht : z.2 ∈ Ioc a b <;> by_cases hx : z.1 ∈ tsupport φ
  all_goals simp_all [image_eq_zero_of_notMem_tsupport]

private noncomputable def averageLine (g : E × ℝ → ℝ) (φ : E → ℝ) (t : ℝ) : ℝ :=
  ∫ x, φ x * g (x, t)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem continuous_averageLine {f : E × ℝ → ℝ} (hf : Continuous f)
    {φ : E → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Continuous (averageLine f φ) := by
  rw [← continuousOn_univ]
  apply continuousOn_integral_of_compact_support (k := tsupport φ) hc
  · exact (hφ.comp continuous_snd |>.mul (hf.comp continuous_swap)).continuousOn
  · intro t x _ hx
    simp [image_eq_zero_of_notMem_tsupport hx]

private theorem locallyIntegrable_averageLine {g : E × ℝ → ℝ} (hg : LocallyIntegrable g volume)
    {φ : E → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    LocallyIntegrable (averageLine g φ) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR, hsub⟩ := hK.isBounded.subset_ball_lt 0 (0 : ℝ)
  have hI : K ⊆ Ioc (-R) R := by
    exact (show K ⊆ Ioo (-R) R by simpa [Real.ball_eq_Ioo] using hsub).trans Ioo_subset_Ioc_self
  exact (integrable_transverse hg hφ hc (-R) R).integral_prod_right.mono_measure
    (Measure.restrict_mono hI le_rfl)

private theorem averageLine_primitive {g : E × ℝ → ℝ} (hg : LocallyIntegrable g volume)
    {φ : E → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) (a b : ℝ) :
    (∫ t in a..b, averageLine g φ t) = ∫ x, φ x * ∫ t in a..b, g (x, t) := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm b a, this b a (le_of_not_ge hab)]
    simp_rw [intervalIntegral.integral_symm b a (f := fun t => g (_, t)), mul_neg, integral_neg]
  simp_rw [intervalIntegral.integral_of_le hab]
  have hint := integrable_transverse hg hφ hc a b
  calc
    _ = ∫ z, φ z.1 * g z ∂((volume : Measure E).prod (volume.restrict (Ioc a b))) :=
      (integral_prod_symm _ hint).symm
    _ = _ := by
      rw [integral_prod _ hint]
      simp_rw [integral_const_mul]

omit [BorelSpace E] in
private theorem locallyIntegrable_linePrimitive {g : E × ℝ → ℝ}
    (hg : LocallyIntegrable g volume) (a b : ℝ) :
    LocallyIntegrable (fun x => ∫ t in a..b, g (x, t)) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  unfold intervalIntegral
  exact (integrable_restricted_box hg hK a b).integral_prod_left.sub
    (integrable_restricted_box hg hK b a).integral_prod_left

private theorem integral_tensor_comm {f : E × ℝ → ℝ} (hf : LocallyIntegrable f volume)
    {φ : E → ℝ} (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {q : ℝ → ℝ} (hq : Continuous q) (hcq : HasCompactSupport q) :
    (∫ z, f z * (φ z.1 * q z.2)) = ∫ t, averageLine f φ t * q t := by
  have hd : HasCompactSupport (fun z : E × ℝ => φ z.1 * q z.2) := by
    apply HasCompactSupport.of_support_subset_isCompact (hcφ.prod hcq)
    intro z hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz), subset_tsupport _ (right_ne_zero_of_mul hz)⟩
  have hI : Integrable (fun z : E × ℝ => f z * (φ z.1 * q z.2)) := by
    have hc : Continuous (fun z : E × ℝ => φ z.1 * q z.2) :=
      (hφ.comp continuous_fst).mul (hq.comp continuous_snd)
    simpa only [smul_eq_mul] using (hf.integrable_smul_right_of_hasCompactSupport hc hd)
  rw [Measure.volume_eq_prod] at hI
  rw [Measure.volume_eq_prod, integral_prod_symm _ hI]
  congr 1
  funext t
  unfold averageLine
  rw [← integral_mul_const]
  congr 1
  funext x
  ring

private theorem averageLine_weak_deriv {f g : E × ℝ → ℝ}
    (hf : Continuous f) (hg : LocallyIntegrable g volume)
    (h : HasWeakDirection f g (0, 1))
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q) (hcq : HasCompactSupport q) :
    (∫ t, averageLine f φ t * deriv q t) = -(∫ t, averageLine g φ t * q t) := by
  let p : E × ℝ → ℝ := fun z => φ z.1 * q z.2
  have hpc : ContDiff ℝ ∞ p :=
    (hφ.comp contDiff_fst).mul (hq.comp contDiff_snd)
  have hps : HasCompactSupport p := by
    apply HasCompactSupport.of_support_subset_isCompact (hcφ.prod hcq)
    intro z hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz), subset_tsupport _ (right_ne_zero_of_mul hz)⟩
  have hderiv (z : E × ℝ) : (fderiv ℝ p z) (0, 1) = φ z.1 * deriv q z.2 := by
    have hφ' := (hφ.differentiable (by simp) z.1).hasFDerivAt.comp z
      (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
    have hq' := (hq.differentiable (by simp) z.2).hasDerivAt
    have hp' := hφ'.mul (hq'.hasFDerivAt.comp z (hasFDerivAt_snd (𝕜 := ℝ) (p := z)))
    have H := congrArg (fun L : E × ℝ →L[ℝ] ℝ => L (0, 1)) hp'.fderiv
    change (fderiv ℝ p z) (0, 1) = _ at H
    simpa [mul_comm] using H
  have H := h p hpc hps
  simp_rw [hderiv, p] at H
  rw [integral_tensor_comm hf.locallyIntegrable hφ.continuous hcφ
    (hq.continuous_deriv (by simp)) hcq.deriv,
    integral_tensor_comm hg hφ.continuous hcφ hq.continuous hcq] at H
  exact H

private theorem ae_eq_linePrimitive {f g : E × ℝ → ℝ}
    (hf : Continuous f) (hg : LocallyIntegrable g volume)
    (h : HasWeakDirection f g (0, 1)) (b : ℝ) :
    ∀ᵐ x, f (x, b) = f (x, 0) + ∫ t in 0..b, g (x, t) := by
  have hc₁ : Continuous (fun x => f (x, b)) := hf.comp (continuous_id.prodMk continuous_const)
  have hc₀ : Continuous (fun x => f (x, 0)) := hf.comp (continuous_id.prodMk continuous_const)
  apply ae_eq_of_integral_contDiff_smul_eq hc₁.locallyIntegrable
    (hc₀.locallyIntegrable.add (locallyIntegrable_linePrimitive hg 0 b))
  intro φ hφ hc
  have hF := eq_primitive_of_weak_deriv (continuous_averageLine hf hφ.continuous hc)
    (locallyIntegrable_averageLine hg hφ.continuous hc)
    (averageLine_weak_deriv hf hg h hφ hc) b
  rw [averageLine_primitive hg hφ.continuous hc] at hF
  have hfirst : Integrable (fun x => φ x * f (x, 0)) :=
    (hφ.continuous.mul hc₀).integrable_of_hasCompactSupport hc.mul_right
  have hsecond : Integrable (fun x => φ x * ∫ t in 0..b, g (x, t)) := by
    simpa only [smul_eq_mul] using
      (locallyIntegrable_linePrimitive hg 0 b).integrable_smul_left_of_hasCompactSupport
        hφ.continuous hc
  simp only [smul_eq_mul, Pi.add_apply, mul_add]
  rw [integral_add hfirst hsecond]
  exact hF

/-- A continuous function with a represented (L^2) weak partial has absolutely
continuous sections on almost every line. Their strong derivatives equal the
given weak partial almost everywhere. -/
theorem ae_acl_of_hasWeakDirection_snd {f g : E × ℝ → ℝ} (hf : Continuous f)
    (hg : MemLp g 2 volume) (h : HasWeakDirection f g (0, 1)) :
    ∀ᵐ x, (∀ a b, AbsolutelyContinuousOnInterval (fun t => f (x, t)) a b) ∧
      ∀ᵐ t, HasDerivAt (fun t => f (x, t)) (g (x, t)) t := by
  have hgLoc := hg.locallyIntegrable (by norm_num)
  have hrat := eventually_countable_forall.mpr (fun b : ℚ => ae_eq_linePrimitive hf hgLoc h b)
  rw [Measure.volume_eq_prod] at hg
  have hL2 := hg.integrable_sq.prod_right_ae
  have hM := hg.aestronglyMeasurable.prodMk_left
  filter_upwards [hrat, hL2, hM] with x hx hx₂ hxM
  have hmem : MemLp (fun t => g (x, t)) 2 volume := (memLp_two_iff_integrable_sq hxM).mpr hx₂
  have hloc := hmem.locallyIntegrable (by norm_num)
  have hi (a b : ℝ) : IntervalIntegrable (fun t => g (x, t)) volume a b :=
    intervalIntegrable_iff.mpr ((hloc.integrableOn_isCompact
        isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hcont : Continuous (fun t => f (x, t)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have hcont' : Continuous (fun b => f (x, 0) + ∫ t in 0..b, g (x, t)) :=
    continuous_const.add (intervalIntegral.continuous_primitive hi 0)
  have heq : (fun t => f (x, t)) = fun b => f (x, 0) + ∫ t in 0..b, g (x, t) := by
    apply Rat.denseRange_cast.equalizer hcont hcont'
    funext b
    exact hx b
  constructor
  · intro a b
    rw [heq]
    have hprim : ∀ t, f (x, 0) + (∫ u in 0..t, g (x, u)) =
        f (x, 0) + (∫ u in 0..a, g (x, u)) + ∫ u in a..t, g (x, u) := by
      intro t
      rw [add_assoc, intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a t)]
    rw [funext hprim]
    have hconst : AbsolutelyContinuousOnInterval
        (fun _ : ℝ => f (x, 0) + ∫ u in 0..a, g (x, u)) a b :=
      (contDiff_const : ContDiff ℝ 1 _).contDiffOn.absolutelyContinuousOnInterval
    exact hconst.fun_add
      ((hi a b).absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc : a ∈ uIcc a b))
  · rw [heq]
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc] with t ht
    exact (hasDerivAt_const t (f (x, 0))).add (ht 0) |>.congr_deriv (zero_add _)

end C187

end
