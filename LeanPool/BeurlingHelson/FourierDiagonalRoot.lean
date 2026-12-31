/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierRootMixture
public import LeanPool.BeurlingHelson.FourierDiagonalCovariance
public import LeanPool.BeurlingHelson.StrongEntropySelector

/-! # Primitive variance and the high-mean set -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierDiagonalRoot
open MeasureTheory WeakVarianceCore WeakMeasureCore FourierRootCovariance FourierRootMixture
    FourierMeasureTransfer
open scoped BigOperators
variable {X τ : Type*} [MeasurableSpace X] [Fintype τ]
variable (μ : Measure X) [IsFiniteMeasure μ]

/-- The variance of the mask family at `x`, the mean of `w t x ^ 2` minus the squared mean. -/
def primitiveVariance (p : τ → ℝ) (w : τ → X → ℝ) (x : X) : ℝ :=
  pairMean p w x x - (meanMask p w x)^2

omit [MeasurableSpace X] in
theorem primitiveVariance_le (p : τ → ℝ) (w : τ → X → ℝ)
    (hp : ∀ t, 0 ≤ p t) (hw : ∀ t x, 0 ≤ w t x) (hw1 : ∀ t x, w t x ≤ 1) (x : X) :
    primitiveVariance p w x ≤ meanMask p w x * (1-meanMask p w x) := by
  have hpair : pairMean p w x x≤meanMask p w x := by
    unfold pairMean meanMask weightedMaskMean
    apply Finset.sum_le_sum
    intro t _
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hw1 t x) (mul_nonneg (hp t) (hw t x))
  unfold primitiveVariance
  nlinarith only [hpair]

omit [MeasurableSpace X] in
theorem clipped_weight (p : τ → ℝ) (w : τ → X → ℝ) (δ e : ℝ)
    (hp : ∀ t, 0 ≤ p t) (hw : ∀ t x, 0 ≤ w t x) (hw1 : ∀ t x, w t x ≤ 1)
    (hδ : 0 < δ) (he : e ≤ δ) (x : X) (hx : δ ≤ meanMask p w x) :
    (primitiveVariance p w x+e)/meanMask p w x ≤ 2 := by
  apply (div_le_iff₀ (hδ.trans_le hx)).2
  nlinarith only [primitiveVariance_le p w hp hw hw1 x,he,hx,sq_nonneg (meanMask p w x)]

/-- The set of points where the mean mask is at least `δ`. -/
def highSet (p : τ → ℝ) (w : τ → X → ℝ) (δ : ℝ) := {x | δ≤meanMask p w x}

theorem highSet_measurable (p : τ → ℝ) (w : τ → X → ℝ) (δ : ℝ)
    (hwm : ∀ t, Measurable (w t)) : MeasurableSet (highSet p w δ) :=
  measurableSet_le measurable_const (meanMask_measurable p w hwm)

theorem restrict_mass (S : Set X) (M : ℝ) (hμ : μ.real Set.univ ≤ M) :
    (μ.restrict S).real Set.univ ≤ M := by
  simp only [Measure.real, Measure.restrict_apply_univ] at *
  exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.subset_univ S))).trans hμ

omit [MeasurableSpace X] in
theorem high_test_bound (p : τ → ℝ) (w : τ → X → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (h : X → ℂ) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x, ‖h x‖ ≤ C) (x : X) :
    ‖(highSet p w δ).indicator (fun x => h x/(Real.sqrt (meanMask p w x):ℂ)) x‖
      ≤ C/Real.sqrt δ := by
  by_cases hx:x∈highSet p w δ
  · rw [Set.indicator_of_mem hx,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
        (Real.sqrt_nonneg _)]
    exact (div_le_div_of_nonneg_right (hb x) (Real.sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left hC (Real.sqrt_pos.2 hδ) (Real.sqrt_le_sqrt hx))
  · rw [Set.indicator_of_notMem hx,norm_zero]
    positivity

/-- Pull back the actual clipped diagonal covariance through the high-set
normalization. No global lower bound on the primitive mean is assumed. -/
theorem high_normalized_bound (p : τ → ℝ) (w : τ → X → ℝ) (δ e lam M : ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (hδ : 0 < δ) (he : e ≤ δ) (hlam : 0 ≤ lam) (hM : 0 < M)
    (hwm : ∀ t, Measurable (w t)) (hw : ∀ t x, 0 ≤ w t x) (hw1 : ∀ t x, w t x ≤ 1)
    (hCov : ∀ (g : X → ℂ), Measurable g → (∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) →
      (∑ t, p t * ‖mlin μ g (fun x => ((w t x - meanMask p w x : ℝ) : ℂ))‖ ^ 2) ≤
        lam / M * (∫ x, ‖g x‖ ^ 2 * (primitiveVariance p w x + e) ∂μ))
    (h : X → ℂ) (hhm : Measurable h) (hh : ∃ C : ℝ, ∀ x, ‖h x‖ ≤ C) :
      ∑ t,p t*‖mlin (μ.restrict (highSet p w δ)) h
        (fun x=>(normalized p w t x:ℂ))‖^2 ≤
          2*lam/M*(∫ x,‖h x‖^2 ∂μ.restrict (highSet p w δ)) := by
  let S := highSet p w δ
  let g : X→ℂ := S.indicator (fun x=>h x/(Real.sqrt (meanMask p w x):ℂ))
  have hS : MeasurableSet S := highSet_measurable p w δ hwm
  have hgm : Measurable g := (hhm.div (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp (meanMask_measurable p w hwm)))).indicator hS
  obtain ⟨C,hC⟩:=hh
  have hC' : 0≤max C 0 := le_max_right _ _
  have hgB : ∀ x,‖g x‖≤max C 0 / Real.sqrt δ :=
    high_test_bound p w δ hδ h (max C 0) hC' (fun x=>(hC x).trans (le_max_left _ _))
  have hcov := hCov g hgm ⟨_,hgB⟩
  have hEq (t : τ) :
      mlin μ g (fun x=>((w t x-meanMask p w x:ℝ):ℂ)) =
       mlin (μ.restrict S) h (fun x=>(normalized p w t x:ℂ)) := by
    unfold mlin
    rw [← integral_indicator hS]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x=>by
      by_cases hx:x∈S
      · simp only [g,Set.indicator_of_mem hx,normalized,Complex.ofReal_div,Complex.ofReal_sub]
        ring
      · simp [g,Set.indicator_of_notMem hx])
  simp only [hEq] at hcov
  have hpoint (x:X) : ‖g x‖^2*(primitiveVariance p w x+e) ≤
      S.indicator (fun x=>2*‖h x‖^2) x := by
    by_cases hx:x∈S
    · simp only [g,Set.indicator_of_mem hx,norm_div,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _),div_pow,Real.sq_sqrt
          (le_trans (le_of_lt hδ) hx)]
      have hq := clipped_weight p w δ e hp hw hw1 hδ he x hx
      calc
        ‖h x‖^2/meanMask p w x*(primitiveVariance p w x+e) =
            ‖h x‖^2*((primitiveVariance p w x+e)/meanMask p w x) := by ring
        _ ≤ ‖h x‖^2*2 := mul_le_mul_of_nonneg_left hq (sq_nonneg _)
        _ = _ := by ring
    · simp [g,Set.indicator_of_notMem hx]
  have hvarm : Measurable (primitiveVariance p w) :=
    ((pairMean_measurable p w hwm).comp (measurable_id.prodMk measurable_id)).sub
      ((meanMask_measurable p w hwm).pow_const 2)
  have hvB (x:X) : ‖primitiveVariance p w x+e‖≤2+|e| := by
    have hhPair := pair_bounds p w hp hp1 hw hw1 x x
    have hhMean := mean_bounds p w hp hp1 hw hw1 x
    rw [Real.norm_eq_abs]
    unfold primitiveVariance
    apply abs_le.mpr
    constructor
    · nlinarith [abs_nonneg e,neg_abs_le e]
    · nlinarith [le_abs_self e]
  have hInt : Integrable (fun x=>‖g x‖^2*(primitiveVariance p w x+e)) μ := by
    apply (integrable_const ((max C 0 / Real.sqrt δ)^2*(2+|e|))).mono'
      ((hgm.norm.pow_const 2).mul (hvarm.add measurable_const)).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x=>by
      change ‖‖g x‖^2*(primitiveVariance p w x+e)‖ ≤ _
      rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul ((sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (hgB x))
        (hvB x) (norm_nonneg _) (by positivity))
  have hInt2 : Integrable (S.indicator (fun x=>2*‖h x‖^2)) μ := by
    apply Integrable.indicator _ hS
    apply (integrable_const (2*(max C 0)^2)).mono'
      (measurable_const.mul (hhm.norm.pow_const 2)).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x=>by
      change ‖(2:ℝ)*‖h x‖^2‖≤_
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
          ((sq_le_sq₀ (norm_nonneg _) hC').2 ((hC x).trans (le_max_left _ _)))
              (by norm_num : (0:ℝ)≤2))
  have hI := integral_mono hInt hInt2 hpoint
  rw [integral_indicator hS,integral_const_mul] at hI
  calc
    _ ≤ lam/M * (∫ x,‖g x‖^2*(primitiveVariance p w x+e) ∂μ) := hcov
    _ ≤ lam/M * (2*(∫ x,‖h x‖^2 ∂μ.restrict S)) :=
      mul_le_mul_of_nonneg_left hI (by positivity)
    _ = _ := by ring

theorem high_root_HS (p : τ → ℝ) (w : τ → X → ℝ) (δ e lam M : ℝ)
    (hp : ∀ t, 0 < p t) (hp1 : ∑ t, p t = 1) (hδ : 0 < δ) (he : e ≤ δ)
    (hlam : 0 ≤ lam) (hM : 0 < M) (hμ : μ.real Set.univ ≤ M)
    (hwm : ∀ t, Measurable (w t)) (hw : ∀ t x, 0 ≤ w t x) (hw1 : ∀ t x, w t x ≤ 1)
    (hCov : ∀ (g : X → ℂ), Measurable g → (∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) →
      (∑ t, p t * ‖mlin μ g (fun x => ((w t x - meanMask p w x : ℝ) : ℂ))‖ ^ 2) ≤
        lam / M * (∫ x, ‖g x‖ ^ 2 * (primitiveVariance p w x + e) ∂μ)) :
    (∫ xy : X×X, (Real.sqrt (pairMean p w xy.1 xy.2)-
      Real.sqrt (meanMask p w xy.1*meanMask p w xy.2))^2
      ∂(μ.restrict (highSet p w δ)).prod (μ.restrict (highSet p w δ))) ≤ 2*lam := by
  have hs := normalized_root_HS (μ.restrict (highSet p w δ)) p w (Real.sqrt (2*lam)) M hp hp1 hM
    (restrict_mass μ (highSet p w δ) M hμ) hwm hw hw1 (fun h hm hb=>by
      rw [Real.sq_sqrt (by positivity)]
      exact high_normalized_bound μ p w δ e lam M (fun t=>(hp t).le) hp1 hδ he hlam hM hwm hw hw1
          hCov h hm hb)
  rwa [Real.sq_sqrt (by positivity)] at hs

/-- Exact connector from the uncentered standardized diagonal invariant. -/
theorem diag_centered_form (p : τ → ℝ) (w : τ → X → ℝ) (e lam M : ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hwm : ∀ t, Measurable (w t)) (hw : ∀ t x, 0 ≤ w t x) (hw1 : ∀ t x, w t x ≤ 1)
    (hCov : FourierDiagonalCovariance.diagBound μ p (fun t x => (w t x : ℂ))
      (fun x => lam / M * (primitiveVariance p w x + e))) :
    ∀ (g : X→ℂ), Measurable g → (∃ C : ℝ,∀ x,‖g x‖≤C) →
      (∑ t,p t*‖mlin μ g (fun x=>((w t x-meanMask p w x:ℝ):ℂ))‖^2) ≤
        lam/M * (∫ x,‖g x‖^2*(primitiveVariance p w x+e) ∂μ) := by
  intro g hm hb
  obtain ⟨C,hC⟩:=hb
  have hh := hCov g hm ⟨max C 0,le_max_right _ _,fun x=>(hC x).trans (le_max_left _ _)⟩
  have hcm (x:X) : vecMean p (fun t x=>(w t x:ℂ)) x = (meanMask p w x:ℂ) := by
    simp [vecMean,cmean,meanMask,weightedMaskMean]
  unfold variance at hh
  simp only [Complex.normSq_eq_norm_sq] at hh
  have heq (t:τ) := StrongEntropySelector.strong_mlin_centered μ g p (fun t x=>(w t x:ℂ))
    hm (max C 0) (le_max_right _ _) (fun x=>(hC x).trans (le_max_left _ _))
      (fun t=>Complex.continuous_ofReal.measurable.comp (hwm t))
      (fun t x=>by rw [Complex.norm_real,Real.norm_of_nonneg (hw t x)]; exact hw1 t x)
      hp hp1 t
  simp only [hcm,←Complex.ofReal_sub] at heq
  simp_rw [←heq] at hh
  have hrearr : (fun x=>‖g x‖^2*(lam/M*(primitiveVariance p w x+e))) =
      fun x=>lam/M*(‖g x‖^2*(primitiveVariance p w x+e)) := by funext x; ring
  rw [hrearr,integral_const_mul] at hh
  exact hh

theorem diag_high_root_HS (p : τ → ℝ) (w : τ → X → ℝ) (δ e lam M : ℝ)
    (hp : ∀ t, 0 < p t) (hp1 : ∑ t, p t = 1) (hδ : 0 < δ) (he : e ≤ δ)
    (hlam : 0 ≤ lam) (hM : 0 < M) (hμ : μ.real Set.univ ≤ M)
    (hwm : ∀ t, Measurable (w t)) (hw : ∀ t x, 0 ≤ w t x) (hw1 : ∀ t x, w t x ≤ 1)
    (hCov : FourierDiagonalCovariance.diagBound μ p (fun t x => (w t x : ℂ))
      (fun x => lam / M * (primitiveVariance p w x + e))) :
    (∫ xy : X×X, (Real.sqrt (pairMean p w xy.1 xy.2)-
      Real.sqrt (meanMask p w xy.1*meanMask p w xy.2))^2
      ∂(μ.restrict (highSet p w δ)).prod (μ.restrict (highSet p w δ))) ≤ 2*lam :=
  high_root_HS μ p w δ e lam M hp hp1 hδ he hlam hM hμ hwm hw hw1
    (diag_centered_form μ p w e lam M (fun t=>(hp t).le) hp1 hwm hw hw1 hCov)

/-- Full high-high root comparison, given each primitive's already verified
root-energy bound on the original finite measure. -/
theorem diag_full_high_root_HS (p : τ → ℝ) (w : τ → X → ℝ) (d : X × X → X) (δ e lam M : ℝ)
    (hp : ∀ t, 0 < p t) (hp1 : ∑ t, p t = 1) (hδ : 0 < δ) (he : e ≤ δ)
    (hlam : 0 ≤ lam) (hM : 0 < M) (hμ : μ.real Set.univ ≤ M)
    (hd : Measurable d) (hwm : ∀ t, Measurable (w t)) (hw : ∀ t x, 0 ≤ w t x)
        (hw1 : ∀ t x, w t x ≤ 1)
    (hprim : ∀ t, (∫ xy : X × X, (Real.sqrt (w t (d xy)) -
      Real.sqrt (w t xy.1 * w t xy.2)) ^ 2 ∂μ.prod μ) ≤ 2 * lam)
    (hCov : FourierDiagonalCovariance.diagBound μ p (fun t x => (w t x : ℂ))
      (fun x => lam / M * (primitiveVariance p w x + e))) :
    (∫ xy : X×X,(Real.sqrt (meanMask p w (d xy))-
      Real.sqrt (meanMask p w xy.1*meanMask p w xy.2))^2
      ∂(μ.restrict (highSet p w δ)).prod (μ.restrict (highSet p w δ)))≤8*lam := by
  let S:=highSet p w δ
  let ν:=μ.restrict S
  have hprod : ν.prod ν ≤ μ.prod μ :=
      Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hprim' (t : τ) :
      (∫ xy : X×X,(Real.sqrt (w t (d xy))-Real.sqrt (w t xy.1*w t xy.2))^2
       ∂ν.prod ν)≤(Real.sqrt (2*lam))^2 := by
    rw [Real.sq_sqrt (by positivity)]
    have hm : Measurable (fun xy : X×X=>(Real.sqrt (w t (d xy))-Real.sqrt (w t xy.1*w t xy.2))^2) :=
      ((Real.continuous_sqrt.measurable.comp ((hwm t).comp hd)).sub
        (Real.continuous_sqrt.measurable.comp
            (((hwm t).comp measurable_fst).mul ((hwm t).comp measurable_snd)))).pow_const 2
    have hi : Integrable (fun xy : X×X=>(Real.sqrt (w t (d xy))-Real.sqrt (w t xy.1*w t xy.2))^2)
        (μ.prod μ) := by
      apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
      exact Filter.Eventually.of_forall (fun xy=>by
        have ha := Real.sqrt_le_sqrt (hw1 t (d xy))
        have hb := Real.sqrt_le_sqrt (show w t xy.1*w t xy.2≤1 from by
          simpa using mul_le_mul (hw1 t xy.1) (hw1 t xy.2) (hw t xy.2) (show (0:ℝ)≤1 by norm_num))
        have ha' : Real.sqrt (w t (d xy))≤1 := ha.trans (by rw [Real.sqrt_one])
        have hb' : Real.sqrt (w t xy.1*w t xy.2)≤1 := hb.trans (by rw [Real.sqrt_one])
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hdiff : |Real.sqrt (w t (d xy))-Real.sqrt (w t xy.1*w t xy.2)|≤1 :=
          abs_le.mpr ⟨by linarith [Real.sqrt_nonneg (w t (d xy))],
            by linarith [Real.sqrt_nonneg (w t xy.1*w t xy.2)]⟩
        rw [←sq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤1)).2 hdiff |>.trans (by norm_num))
    exact (integral_mono_measure hprod (Filter.Eventually.of_forall (fun _=>sq_nonneg _)) hi).trans
        (hprim t)
  have hroot := full_primitive_root_HS ν p w d (Real.sqrt (2*lam)) (Real.sqrt (2*lam)) M
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hp hp1 hM (restrict_mass μ S M hμ)
    hd hwm hw hw1 hprim' (fun h hm hb=>by
      rw [Real.sq_sqrt (by positivity)]
      exact high_normalized_bound μ p w δ e lam M (fun t=>(hp t).le) hp1 hδ he hlam hM
        hwm hw hw1 (diag_centered_form μ p w e lam M (fun t=>(hp t).le) hp1 hwm hw hw1 hCov) h hm
            hb)
  have heq : (Real.sqrt (2*lam)+Real.sqrt (2*lam))^2=8*lam := by
    nlinarith [Real.sq_sqrt (show 0≤2*lam by positivity)]
  rwa [heq] at hroot

/-- Exact primitive character root-energy from the standardized diagonal
invariant. This is the primitive premise used by the full high-high result. -/
theorem diag_primitive_root_HS (ν : Measure ℝ) [IsFiniteMeasure ν] (p : τ → ℝ) (s : τ → ℝ)
    (e lam M : ℝ) (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (hlam : 0 ≤ lam) (hM : 0 < M) (hν : ν.real Set.univ ≤ M)
    (hCov : FourierDiagonalCovariance.diagBound ν p (fun t => χ (s t))
      (FourierDiagonalCovariance.diagWeight p (fun t => χ (s t)) (lam / M) e)) :
    (∫ xy : ℝ×ℝ, |‖witnessMean p s (xy.1-xy.2)‖-
      ‖witnessMean p s xy.1‖*‖witnessMean p s xy.2‖|^2 ∂ν.prod ν)≤2*lam := by
  let a : τ→ℝ→ℂ := fun t=>χ (s t)
  let b : τ→ℝ→ℂ := fun t x=>a t x-vecMean p a x
  have ha (t : τ) (x : ℝ) : ‖a t x‖≤1 := (χ_norm _ _).le
  have ham (t:τ) : Measurable (a t) := χ_measurable _
  have hm := StrongEntropySelector.strong_meanM p a ham
  have hbm (t:τ) : Measurable (b t) := (ham t).sub hm
  have hmean (x:ℝ) := vecMean_bound p a hp hp1 ha x
  have hb (t:τ) (x:ℝ) : ‖b t x‖≤2 :=
    (norm_sub_le _ _).trans (by linarith [ha t x,hmean x])
  have hdiag (x:ℝ) : ∑ t,p t*‖b t x‖^2≤1 := by
    have hv := variance_second_moment p (fun t=>a t x) hp1
    unfold variance at hv
    simp only [Complex.normSq_eq_norm_sq] at hv
    change (∑ t,p t*‖b t x‖^2) = _ at hv
    have hn (t:τ) : ‖a t x‖=1:=χ_norm _ _
    simp only [hn,one_pow,mul_one,hp1] at hv
    linarith only [hv,sq_nonneg (‖cmean p (fun t=>a t x)‖)]
  have htrace := gram_trace_bound ν p b 2 M hν (by norm_num) hbm hb hdiag
  have hCov' : FourierDiagonalCovariance.diagBound ν p a (fun _=>2*lam/M) := by
    apply FourierDiagonalCovariance.diag_mono ν p a
      (FourierDiagonalCovariance.diagWeight p a (lam/M) e) (fun _=>2*lam/M)
      (FourierDiagonalCovariance.diagWeight_measurable p a (lam/M) e ham) measurable_const
      (2*lam/M) (2*lam/M)
    · intro x
      unfold FourierDiagonalCovariance.diagWeight
      have h0 : 0≤lam/M*(1-‖vecMean p a x‖^2+e) := by
        apply mul_nonneg (by positivity)
        nlinarith only [hmean x,norm_nonneg (vecMean p a x),he0]
      rw [abs_of_nonneg h0]
      calc
        _ ≤ lam/M*2 :=
            mul_le_mul_of_nonneg_left (by nlinarith only [he1,sq_nonneg (‖vecMean p a x‖)])
                (by positivity)
        _ = _ := by ring
    · intro x
      exact le_of_eq (abs_of_nonneg (by positivity))
    · intro x
      unfold FourierDiagonalCovariance.diagWeight
      calc
        _ ≤ lam/M*2 :=
            mul_le_mul_of_nonneg_left (by nlinarith only [he1,sq_nonneg (‖vecMean p a x‖)])
                (by positivity)
        _ = _ := by ring
    · exact hCov
  have hStrong : ∀ (h : ℝ→ℂ), Measurable h → (∃ C : ℝ,∀ x,‖h x‖≤C) →
      ∑ t,p t*‖mlin ν h (b t)‖^2≤(Real.sqrt (2*lam))^2/M*(∫ x,‖h x‖^2 ∂ν) := by
    intro h hhm hh
    obtain ⟨C,hC⟩:=hh
    have hv := hCov' h hhm ⟨max C 0,le_max_right _ _,fun x=>(hC x).trans (le_max_left _ _)⟩
    unfold variance at hv
    simp only [Complex.normSq_eq_norm_sq] at hv
    have heq (t:τ) := StrongEntropySelector.strong_mlin_centered ν h p a hhm (max C 0)
        (le_max_right _ _) (fun x=>(hC x).trans (le_max_left _ _)) ham ha hp hp1 t
    simp_rw [←heq] at hv
    have hrearr : (fun x:ℝ=>‖h x‖^2*(2*lam/M)) = fun x=>2*lam/M*‖h x‖^2:=by funext x; ring
    rw [hrearr,integral_const_mul] at hv
    rw [Real.sq_sqrt (by positivity)]
    exact hv
  have h0 := strong_weak_HS ν p b 2 (Real.sqrt (2*lam)) M hM hp hp1 (by norm_num) hbm hb htrace
      hStrong
  rw [Real.sq_sqrt (by positivity)] at h0
  have h : (∫ xy : ℝ×ℝ, ‖covResidual p (fun t => χ (s t)) xy.1 xy.2‖^2 ∂ν.prod ν)≤2*lam := by
    have heq (xy:ℝ×ℝ) : gramKernel p b xy.1 xy.2 = covResidual p (fun t=>χ (s t)) xy.1 xy.2 :=
      centeredGram_eq_residual p a hp1 xy.1 xy.2
    simpa only [heq] using h0
  let m := witnessMean p s
  have hm : Continuous m := by
    unfold m witnessMean vecMean cmean
    exact continuous_finsetSum _ (fun t _ => continuous_const.mul (by unfold χ;fun_prop))
  have hM (x : ℝ) : ‖m x‖≤1 := vecMean_bound p (fun t => χ (s t)) hp hp1
    (fun _ _ => (χ_norm _ _).le) x
  have hpoint (xy : ℝ×ℝ) :
      |‖m (xy.1-xy.2)‖-‖m xy.1‖*‖m xy.2‖|^2≤‖covResidual p (fun t => χ (s t)) xy.1 xy.2‖^2 := by
    have hnorm := abs_norm_sub_norm_le (m (xy.1-xy.2)) (m xy.1*(starRingEnd ℂ) (m xy.2))
    rw [norm_mul,Complex.norm_conj] at hnorm
    rw [witness_covariance_exact]
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hnorm
  have hI : Integrable (fun xy : ℝ×ℝ => |‖m (xy.1-xy.2)‖-‖m xy.1‖*‖m xy.2‖|^2) (ν.prod ν) := by
    have hmeas : Measurable (fun xy : ℝ×ℝ => |‖m (xy.1-xy.2)‖-‖m xy.1‖*‖m xy.2‖|^2) :=
      (continuous_abs.measurable.comp
          (((hm.measurable.comp (measurable_fst.sub measurable_snd)).norm).sub
        ((hm.measurable.comp measurable_fst).norm.mul
            (hm.measurable.comp measurable_snd).norm))).pow_const 2
    apply (integrable_const (1:ℝ)).mono' hmeas.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun xy => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : ‖m xy.1‖*‖m xy.2‖≤1 := by
        simpa using mul_le_mul (hM xy.1) (hM xy.2) (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
      have hh : |‖m (xy.1-xy.2)‖-‖m xy.1‖*‖m xy.2‖|≤1 := abs_le.mpr
        ⟨by linarith [norm_nonneg (m (xy.1-xy.2))],
          by linarith [hM (xy.1-xy.2),
            mul_nonneg (norm_nonneg (m xy.1)) (norm_nonneg (m xy.2))]⟩
      simpa using (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤1)).mpr hh)
  have hJ : Integrable (fun xy : ℝ×ℝ => ‖covResidual p (fun t => χ (s t)) xy.1 xy.2‖^2)
      (ν.prod ν) := by
    apply (integrable_const (4:ℝ)).mono'
      ((measurable_covResidual_pair p (fun t => χ (s t)) (fun _ => χ_measurable _)).norm.pow_const
          2).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun xy => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hh := measure_covResidual_bound p (fun t => χ (s t)) hp hp1
        (fun _ _ => (χ_norm _ _).le) xy.1 xy.2
      nlinarith [norm_nonneg (covResidual p (fun t => χ (s t)) xy.1 xy.2)])
  exact (integral_mono hI hJ hpoint).trans h

/-- The literal Fourier primitive witnesses, mixed into their actual mask
center: high-high root energy ≤ 8λ, assuming only the two diagonal invariants. -/
theorem actual_diagonal_high_root {ι : Type*} [Fintype ι] (ν : Measure ℝ) [IsFiniteMeasure ν]
    (p : τ → ℝ) (q : τ → ι → ℝ) (s : τ → ι → ℝ) (δ e ep lam M : ℝ)
    (hp : ∀ t, 0 < p t) (hp1 : ∑ t, p t = 1) (hδ : 0 < δ) (hep : ep ≤ δ)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (hlam : 0 ≤ lam) (hM : 0 < M) (hν : ν.real Set.univ ≤ M)
    (hq : ∀ t i, 0 ≤ q t i) (hq1 : ∀ t, ∑ i, q t i = 1)
    (hprim : ∀ t, FourierDiagonalCovariance.diagBound ν (q t) (fun i => χ (s t i))
      (FourierDiagonalCovariance.diagWeight (q t) (fun i => χ (s t i)) (lam / M) e))
    (hCov : FourierDiagonalCovariance.diagBound ν p
      (fun t x => ((‖witnessMean (q t) (s t) x‖ ^ 2 : ℝ) : ℂ))
      (fun x => lam / M *
          (primitiveVariance p (fun t x => ‖witnessMean (q t) (s t) x‖ ^ 2) x + ep))) :
    let w : τ→ℝ→ℝ := fun t x=>‖witnessMean (q t) (s t) x‖^2
    (∫ xy : ℝ×ℝ,(Real.sqrt (meanMask p w (xy.1-xy.2))-
      Real.sqrt (meanMask p w xy.1*meanMask p w xy.2))^2
      ∂(ν.restrict (highSet p w δ)).prod (ν.restrict (highSet p w δ)))≤8*lam := by
  let w : τ→ℝ→ℝ:=fun t x=>‖witnessMean (q t) (s t) x‖^2
  have hwm (t : τ) : Measurable (w t) := by
    apply Measurable.pow_const _ 2
    apply Measurable.norm
    unfold witnessMean vecMean cmean
    exact Finset.measurable_sum _ (fun i _=>measurable_const.mul (χ_measurable _))
  have hw (t : τ) (x : ℝ) : 0≤w t x:=sq_nonneg _
  have hw1 (t : τ) (x : ℝ) : w t x≤1 := by
    have h:=vecMean_bound (q t) (fun i=>χ (s t i)) (hq t) (hq1 t) (fun _ _=>(χ_norm _ _).le) x
    change ‖witnessMean (q t) (s t) x‖≤1 at h
    exact (pow_le_one₀ (norm_nonneg _) h)
  have hP (t:τ) : (∫ xy : ℝ×ℝ,(Real.sqrt (w t (xy.1-xy.2))-
      Real.sqrt (w t xy.1*w t xy.2))^2 ∂ν.prod ν)≤2*lam := by
    unfold w
    simp only [←mul_pow,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    have h := diag_primitive_root_HS ν (q t) (s t) e lam M (hq t) (hq1 t) he0 he1 hlam hM hν
        (hprim t)
    simpa only [sq_abs] using h
  exact diag_full_high_root_HS ν p w (fun xy=>xy.1-xy.2) δ ep lam M hp hp1 hδ hep hlam hM hν
    (measurable_fst.sub measurable_snd) hwm hw hw1 hP hCov

end FourierDiagonalRoot

end
end FourierBank
