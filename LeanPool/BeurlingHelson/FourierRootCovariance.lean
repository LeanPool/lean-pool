/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierMeasureTransfer
public import LeanPool.BeurlingHelson.FourierMeasureSelfCharge
public import LeanPool.BeurlingHelson.WeakMeasureSelection

/-! # Gram kernels and root-error energy -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierRootCovariance
open MeasureTheory WeakVarianceCore WeakMeasureCore FourierMeasureTransfer
open scoped BigOperators
variable {X τ : Type*} [MeasurableSpace X] [Fintype τ]
variable (μ : Measure X) [IsFiniteMeasure μ]

private theorem complexInt {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    (f : Y → ℂ) (C : ℝ) (hm : Measurable f) (hb : ∀ x, ‖f x‖ ≤ C) : Integrable f ν :=
  (integrable_const C).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hb)

/-- The kernel `∑ t, p t * b t x * conj (b t y)`. -/
def gramKernel (p : τ → ℝ) (b : τ → X → ℂ) (x y : X) : ℂ :=
  ∑ t,(p t:ℂ)*b t x*(starRingEnd ℂ) (b t y)

/-- The inner product `∫ b s x * conj (b t x) ∂μ` of two members of the family. -/
def gramInner (b : τ → X → ℂ) (s t : τ) : ℂ :=
  ∫ x,b s x*(starRingEnd ℂ) (b t x) ∂μ

theorem gramKernel_measurable (p : τ → ℝ) (b : τ → X → ℂ) (hbm : ∀ t, Measurable (b t)) :
    Measurable (fun xy : X×X => gramKernel p b xy.1 xy.2) := by
  unfold gramKernel
  exact Finset.measurable_sum _ (fun t _ => (measurable_const.mul ((hbm t).comp measurable_fst)).mul
    (Complex.continuous_conj.measurable.comp ((hbm t).comp measurable_snd)))

omit [MeasurableSpace X] in
theorem gramKernel_bound (p : τ → ℝ) (b : τ → X → ℂ) (B : ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (hB : 0 ≤ B)
    (hb : ∀ t x, ‖b t x‖ ≤ B) (x y : X) :
    ‖gramKernel p b x y‖≤B^2 := by
  unfold gramKernel
  calc
    _ ≤ ∑ t,‖(p t:ℂ)*b t x*(starRingEnd ℂ) (b t y)‖ := norm_sum_le _ _
    _ ≤ ∑ t,p t*B^2 := by
      apply Finset.sum_le_sum
      intro t _
      rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (hp t)]
      rw [mul_assoc,pow_two]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hb t x) (hb t y) (norm_nonneg _) hB) (hp t)
    _ = B^2 := by rw [←Finset.sum_mul,hp1,one_mul]

theorem gram_HS_exact (p : τ → ℝ) (b : τ → X → ℂ) (B : ℝ)
    (hp : ∀ t, 0 ≤ p t) (_hp1 : ∑ t, p t = 1) (hB : 0 ≤ B)
    (hbm : ∀ t, Measurable (b t)) (hb : ∀ t x, ‖b t x‖ ≤ B) :
    (∫ xy : X×X, ‖gramKernel p b xy.1 xy.2‖^2 ∂μ.prod μ) =
        ∑ st : τ×τ,p st.1*p st.2*‖gramInner μ b st.1 st.2‖^2 := by
  let F (s t : τ) (x : X) := b s x*(starRingEnd ℂ) (b t x)
  have hFm (s t : τ) : Measurable (F s t) :=
    (hbm s).mul (Complex.continuous_conj.measurable.comp (hbm t))
  have hFb (s t : τ) (x : X) : ‖F s t x‖≤B^2 := by
    unfold F
    rw [norm_mul,Complex.norm_conj,pow_two]
    exact mul_le_mul (hb s x) (hb t x) (norm_nonneg _) hB
  let T (st : τ×τ) (xy : X×X) : ℂ :=
    ((p st.1*p st.2:ℝ):ℂ)*F st.1 st.2 xy.1*(starRingEnd ℂ) (F st.1 st.2 xy.2)
  have hTm (st : τ×τ) : Measurable (T st) :=
    (measurable_const.mul ((hFm _ _).comp measurable_fst)).mul
      (Complex.continuous_conj.measurable.comp ((hFm _ _).comp measurable_snd))
  have hTI (st : τ×τ) : Integrable (T st) (μ.prod μ) := by
    apply complexInt (μ.prod μ) _ (p st.1*p st.2*(B^2*B^2)) (hTm st)
    intro xy
    unfold T
    rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (hp _) (hp _)),mul_assoc]
    exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hFb _ _ _) (hFb _ _ _) (norm_nonneg _) (sq_nonneg _))
      (mul_nonneg (hp _) (hp _))
  have hpoint (xy : X×X) :
      (((‖gramKernel p b xy.1 xy.2‖^2:ℝ):ℂ)) = ∑ st : τ×τ,T st xy := by
    rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
    unfold gramKernel
    simp only [map_sum,map_mul,Complex.conj_ofReal,Complex.conj_conj]
    rw [Finset.sum_mul,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    unfold T F
    simp only [Complex.ofReal_mul,map_mul,Complex.conj_conj]
    ring
  apply Complex.ofReal_injective
  push_cast
  have hreal : Complex.ofReal (∫ xy : X×X, ‖gramKernel p b xy.1 xy.2‖^2 ∂μ.prod μ) =
      ∫ xy : X×X, ((‖gramKernel p b xy.1 xy.2‖^2:ℝ):ℂ) ∂μ.prod μ := integral_ofReal.symm
  rw [hreal]
  have he : (fun xy : X×X => (((‖gramKernel p b xy.1 xy.2‖^2:ℝ):ℂ))) =
      fun xy => ∑ st : τ×τ,T st xy := funext hpoint
  rw [he,integral_finsetSum _ (fun st _ => hTI st)]
  apply Finset.sum_congr rfl
  intro st _
  have hterm : (∫ xy,T st xy ∂μ.prod μ) =
      ((p st.1*p st.2:ℝ):ℂ) * ((∫ x,F st.1 st.2 x ∂μ)*
        (starRingEnd ℂ) (∫ x,F st.1 st.2 x ∂μ)) := by
    unfold T
    have he : (fun xy : X×X => ((p st.1*p st.2:ℝ):ℂ)*F st.1 st.2 xy.1*
      (starRingEnd ℂ) (F st.1 st.2 xy.2)) =
      fun xy => ((p st.1*p st.2:ℝ):ℂ)*(F st.1 st.2 xy.1*
        (starRingEnd ℂ) (F st.1 st.2 xy.2)) := by funext xy;ring
    rw [he,integral_const_mul]
    have hprod : (∫ xy : X×X,F st.1 st.2 xy.1*(starRingEnd ℂ) (F st.1 st.2 xy.2) ∂μ.prod μ) =
      (∫ x,F st.1 st.2 x ∂μ)*(∫ y,(starRingEnd ℂ) (F st.1 st.2 y) ∂μ) :=
      integral_prod_mul (F st.1 st.2) (fun y => (starRingEnd ℂ) (F st.1 st.2 y))
    rw [hprod,integral_conj]
  rw [hterm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- The Gram kernel of the family `a` centered at its `p`-mean. -/
def centeredGram (p : τ → ℝ) (a : τ → X → ℂ) (x y : X) : ℂ :=
  gramKernel p (fun t x => a t x-vecMean p a x) x y

omit [MeasurableSpace X] in
theorem centeredGram_eq_residual (p : τ → ℝ) (a : τ → X → ℂ) (hp1 : ∑ t, p t = 1) (x y : X) :
    centeredGram p a x y = covResidual p a x y := by
  unfold centeredGram gramKernel covResidual cmean
  have hzero : ∑ t,(p t:ℂ)*(a t x-vecMean p a x)=0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul]
    rw [show (∑ t,(p t:ℂ))=(1:ℂ) by exact_mod_cast hp1,one_mul]
    simp [vecMean,cmean]
  calc
    _ = (∑ t,(p t:ℂ)*((a t x-vecMean p a x)*(starRingEnd ℂ) (a t y))) -
        (∑ t,(p t:ℂ)*(a t x-vecMean p a x))*(starRingEnd ℂ) (vecMean p a y) := by
      rw [Finset.sum_mul,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro t _
      rw [map_sub]
      ring
    _ = _ := by rw [hzero,zero_mul,sub_zero]

theorem weak_centered_HS (p : τ → ℝ) (a : τ → X → ℂ) (α : ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (ham : ∀ t, Measurable (a t)) (ha : ∀ t x, ‖a t x‖ ≤ 1)
    (hweak : mweak μ p a (α ^ 2)) :
    (∫ xy : X×X, ‖covResidual p a xy.1 xy.2‖^2 ∂μ.prod μ)≤4*α^2 := by
  let b : τ→X→ℂ := fun t x => a t x-vecMean p a x
  have hm : Measurable (vecMean p a) := by
    unfold vecMean cmean
    exact Finset.measurable_sum _ (fun t _ => measurable_const.mul (ham t))
  have hbm (t : τ) : Measurable (b t) := (ham t).sub hm
  have hb (t : τ) (x : X) : ‖b t x‖≤2 :=
    (norm_sub_le _ _).trans (by linarith [ha t x,vecMean_bound p a hp hp1 ha x])
  have h := gram_HS_exact μ p b 2 hp hp1 (by norm_num) hbm hb
  have hK : (∫ xy : X×X, ‖gramKernel p b xy.1 xy.2‖^2 ∂μ.prod μ) =
      ∫ xy : X×X, ‖covResidual p a xy.1 xy.2‖^2 ∂μ.prod μ := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun xy => by
      change ‖gramKernel p b xy.1 xy.2‖^2=‖covResidual p a xy.1 xy.2‖^2
      rw [← centeredGram_eq_residual p a hp1 xy.1 xy.2]
      rfl)
  rw [hK] at h
  have hbound (t : τ) : ∑ s,p s*‖gramInner μ b s t‖^2≤4*α^2 := by
    let H : X→ℂ := fun x => (starRingEnd ℂ) (b t x)/2
    have hHm : Measurable H := (Complex.continuous_conj.measurable.comp (hbm t)).div_const _
    have hH (x : X) : ‖H x‖≤1 := by
      unfold H
      rw [norm_div,Complex.norm_conj]
      norm_num
      linarith [hb t x]
    have he (s : τ) : gramInner μ b s t = 2*mlin μ H (b s) := by
      unfold gramInner mlin H
      rw [←integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by ring)
    have hV := hweak H hHm hH
    change ∑ s,p s*‖mlin μ H (b s)‖^2≤α^2 at hV
    simp only [he,norm_mul]
    norm_num
    have he' : (∑ s,p s*(2*‖mlin μ H (b s)‖)^2)=4*∑ s,p s*‖mlin μ H (b s)‖^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring
    rw [he']
    linarith
  rw [h,Fintype.sum_prod_type,Finset.sum_comm]
  calc
    _ = ∑ t,p t*(∑ s,p s*‖gramInner μ b s t‖^2) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ ≤ ∑ t,p t*(4*α^2) :=
        Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hbound t) (hp t))
    _ = 4*α^2 := by rw [←Finset.sum_mul,hp1,one_mul]

theorem strong_weak_HS (p : τ → ℝ) (b : τ → X → ℂ) (B α M : ℝ)
    (hM : 0 < M) (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hB : 0 ≤ B) (hbm : ∀ t, Measurable (b t)) (hb : ∀ t x, ‖b t x‖ ≤ B)
    (htrace : ∑ t, p t * (∫ x, ‖b t x‖ ^ 2 ∂μ) ≤ M)
    (hStrong : ∀ (h : X → ℂ), Measurable h → (∃ C : ℝ, ∀ x, ‖h x‖ ≤ C) →
      ∑ s, p s * ‖mlin μ h (b s)‖ ^ 2 ≤ α ^ 2 / M * (∫ x, ‖h x‖ ^ 2 ∂μ)) :
    (∫ xy : X×X, ‖gramKernel p b xy.1 xy.2‖^2 ∂μ.prod μ)≤α^2 := by
  have h := gram_HS_exact μ p b B hp hp1 hB hbm hb
  have hbound (t : τ) : ∑ s,p s*‖gramInner μ b s t‖^2 ≤ α^2/M*(∫ x,‖b t x‖^2 ∂μ) := by
    let h : X→ℂ := fun x => (starRingEnd ℂ) (b t x)
    have he (s : τ) : gramInner μ b s t = mlin μ h (b s) := by
      unfold gramInner mlin h
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => mul_comm _ _)
    simp only [he]
    have h' := hStrong h (Complex.continuous_conj.measurable.comp (hbm t))
      ⟨B,fun x => by simp [h,hb t x]⟩
    simpa only [h,Complex.norm_conj] using h'
  have hpcoeff : 0≤α^2/M := by positivity
  rw [h,Fintype.sum_prod_type,Finset.sum_comm]
  calc
    _ = ∑ t,p t*(∑ s,p s*‖gramInner μ b s t‖^2) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ ≤ ∑ t,p t*(α^2/M*(∫ x,‖b t x‖^2 ∂μ)) :=
      Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hbound t) (hp t))
    _ = α^2/M * ∑ t,p t*(∫ x,‖b t x‖^2 ∂μ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ ≤ α^2/M*M := mul_le_mul_of_nonneg_left htrace hpcoeff
    _ = α^2 := div_mul_cancel₀ _ hM.ne'

theorem gram_trace_bound (p : τ → ℝ) (b : τ → X → ℂ) (B M : ℝ)
    (hμ : μ.real Set.univ ≤ M)
    (_hp : ∀ t, 0 ≤ p t) (hB : 0 ≤ B)
    (hbm : ∀ t, Measurable (b t)) (hb : ∀ t x, ‖b t x‖ ≤ B)
    (hdiag : ∀ x, ∑ t, p t * ‖b t x‖ ^ 2 ≤ 1) :
    ∑ t,p t*(∫ x,‖b t x‖^2 ∂μ)≤M := by
  have hI (t : τ) : Integrable (fun x => ‖b t x‖^2) μ := by
    apply (integrable_const (B^2)).mono' ((hbm t).norm.pow_const 2).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (sq_le_sq₀ (norm_nonneg _) hB).mpr (hb t x))
  have hJ : Integrable (fun x => ∑ t,p t*‖b t x‖^2) μ :=
    integrable_finsetSum _ (fun t _ => (hI t).const_mul _)
  have h := integral_mono hJ (integrable_const (1:ℝ)) hdiag
  rw [integral_finsetSum _ (fun t _ => (hI t).const_mul _)] at h
  simp only [integral_const_mul,integral_const,smul_eq_mul,mul_one] at h
  exact h.trans hμ

theorem ordinary_root_HS (ν : Measure ℝ) [IsFiniteMeasure ν] (p : τ → ℝ) (s : τ → ℝ) (α : ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hweak : mweak ν p (fun t => χ (s t)) (α ^ 2)) :
    (∫ xy : ℝ×ℝ, |‖witnessMean p s (xy.1-xy.2)‖-
      ‖witnessMean p s xy.1‖*‖witnessMean p s xy.2‖|^2 ∂ν.prod ν)≤4*α^2 := by
  have h := weak_centered_HS ν p (fun t => χ (s t)) α hp hp1
    (fun _ => χ_measurable _) (fun _ _ => (χ_norm _ _).le) hweak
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

section RootSelf
open FourierWeightedResidual FourierMeasureSelfCharge WeakMeasureSelection

theorem floor_root_weighted_scalar (x y v δ t : ℝ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hv : 0 ≤ v) (hv1 : v ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.sqrt (x*y)*floorError x y v δ t ≤
      2*|Real.sqrt (x*y)-Real.sqrt v|+Real.sqrt δ := by
  have sq1 : ∀ a : ℝ,a≤1 → Real.sqrt a≤1 := fun a ha => by simpa using Real.sqrt_le_sqrt ha
  have h := weighted_pair_residual (Real.sqrt x) (Real.sqrt y) (Real.sqrt v) (Real.sqrt δ) (2*t)
    (Real.sqrt_nonneg _) (sq1 _ hx1) (Real.sqrt_nonneg _) (sq1 _ hy1)
    (Real.sqrt_nonneg _) (sq1 _ hv1) (Real.sqrt_pos.2 hδ) (sq1 _ hδ1)
    (by linarith) (by linarith)
  rw [←Real.sqrt_mul hx,←sqrt_max x δ,←sqrt_max y δ,←Real.sqrt_mul (hx.trans (le_max_left x δ)),
    ←Real.sqrt_mul hδ.le,←sqrt_max v (δ*δ),sqrt_rpow_double _ _
        (mul_nonneg (hx.trans (le_max_left x δ)) (hy.trans (le_max_left y δ))),
    sqrt_rpow_double _ _ (hv.trans (le_max_left v (δ*δ))),Real.mul_rpow
        (hx.trans (le_max_left x δ)) (hy.trans (le_max_left y δ))] at h
  exact h

theorem full_root_weighted_scalar (a b c δ : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hd : 0 < δ) (hd1 : δ ≤ 1) :
    Real.sqrt (a*b)*fullResidual a b c δ ≤
      2*|Real.sqrt (a*b)-Real.sqrt c|+Real.sqrt δ := by
  by_cases hs : Real.sqrt (a*b)=0
  · rw [hs,zero_mul]; positivity
  · have hp : 0<Real.sqrt (a*b) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs)
    rw [mul_comm]
    apply (le_div_iff₀ hp).mp
    unfold fullResidual
    have hne : (((fun t => floorError a b c δ t) '' Set.Icc (0:ℝ) 1):Set ℝ).Nonempty :=
      ⟨floorError a b c δ 0,⟨0,by norm_num,rfl⟩⟩
    apply csSup_le hne
    · rintro v ⟨t,ht,rfl⟩
      apply (le_div_iff₀ hp).mpr
      rw [mul_comm]
      exact floor_root_weighted_scalar a b c δ t ha ha1 hb hb1 hc hc1 hd hd1 ht.1 ht.2

/-- The difference `√(w (x - y)) - √(w x * w y)`. -/
def rootError (w : ℝ → ℝ) (xy : ℝ × ℝ) : ℝ :=
  Real.sqrt (w (xy.1-xy.2))-Real.sqrt (w xy.1*w xy.2)

/-- The squared `L^2` norm of `rootError w` over the product measure. -/
def rootErrorEnergy (ν : Measure ℝ) (w : ℝ → ℝ) : ℝ :=
  ∫ xy : ℝ×ℝ, (rootError w xy)^2 ∂ν.prod ν

theorem rootError_measurable (w : ℝ → ℝ) (hwm : Measurable w) : Measurable (rootError w) := by
  unfold rootError
  exact (Real.continuous_sqrt.measurable.comp (hwm.comp (measurable_fst.sub measurable_snd))).sub
    (Real.continuous_sqrt.measurable.comp ((hwm.comp measurable_fst).mul (hwm.comp measurable_snd)))

theorem rootError_bound (w : ℝ → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) (xy : ℝ × ℝ) :
    |rootError w xy|≤1 := by
  unfold rootError
  have h1 : Real.sqrt (w (xy.1-xy.2))≤1 := by simpa using Real.sqrt_le_sqrt (hw1 _)
  have h2 : Real.sqrt (w xy.1*w xy.2)≤1 := by
    have hh : w xy.1*w xy.2≤1 := by
      simpa using mul_le_mul (hw1 xy.1) (hw1 xy.2) (hw xy.2) (by norm_num : (0:ℝ)≤1)
    simpa using Real.sqrt_le_sqrt hh
  exact abs_le.mpr ⟨by linarith [Real.sqrt_nonneg (w (xy.1-xy.2))],
    by linarith [Real.sqrt_nonneg (w xy.1*w xy.2)]⟩

theorem rootError_integrable (ν : Measure ℝ) [IsFiniteMeasure ν] (w : ℝ → ℝ)
    (hwm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) :
    Integrable (fun xy => (rootError w xy)^2) (ν.prod ν) := by
  apply (integrable_const (1:ℝ)).mono'
      ((rootError_measurable w hwm).pow_const 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun xy => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤1)).mpr (rootError_bound w hw hw1 xy)
    simpa only [sq_abs,one_pow] using h)

theorem integrated_root_charge {Y : Type*} [MeasurableSpace Y] (ρ : Measure Y) [IsFiniteMeasure ρ]
    (a b c R : Y → ℝ) (δ M E : ℝ)
    (hMass : ρ.real Set.univ ≤ M ^ 2) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (haM : Measurable a) (hbM : Measurable b) (hcM : Measurable c) (hRM : Measurable R)
    (ha : ∀ x, 0 ≤ a x) (ha1 : ∀ x, a x ≤ 1)
    (hb : ∀ x, 0 ≤ b x) (hb1 : ∀ x, b x ≤ 1)
    (hc : ∀ x, 0 ≤ c x) (hc1 : ∀ x, c x ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hR : ∀ x, R x = fullResidual (a x) (b x) (c x) δ)
    (hErr : (∫ x, |Real.sqrt (a x * b x) - Real.sqrt (c x)| ^ 2 ∂ρ) ≤ E ^ 2) :
    (∫ x,R x*Real.sqrt (a x*b x) ∂ρ)≤M^2*Real.sqrt δ+2*M*E := by
  let K : Y→ℝ := fun x => |Real.sqrt (a x*b x)-Real.sqrt (c x)|
  have hAB (x : Y) : Real.sqrt (a x*b x)≤1 := by
    have h1 : a x*b x≤1 := by simpa using mul_le_mul (ha1 x) (hb1 x) (hb x) (by norm_num : (0:ℝ)≤1)
    simpa using Real.sqrt_le_sqrt h1
  have hKm : Measurable K := continuous_abs.measurable.comp
    ((Real.continuous_sqrt.measurable.comp (haM.mul hbM)).sub
        (Real.continuous_sqrt.measurable.comp hcM))
  have hKb (x : Y) : K x≤1 := by
    unfold K
    have h1 : Real.sqrt (c x)≤1 := by simpa using Real.sqrt_le_sqrt (hc1 x)
    exact abs_le.mpr ⟨by linarith [Real.sqrt_nonneg (a x*b x)],
      by linarith [hAB x,Real.sqrt_nonneg (c x)]⟩
  have hKI : Integrable K ρ :=
    (integrable_const (1:ℝ)).mono' hKm.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by
        rw [Real.norm_of_nonneg (abs_nonneg (Real.sqrt (a x*b x)-Real.sqrt (c x)))]
        exact hKb x))
  have hCS := integral_square_CS ρ K 1 hKm (fun _ => abs_nonneg _) hKb
  have hL20 : 0≤∫ x,K x^2 ∂ρ := integral_nonneg (fun _ => sq_nonneg _)
  have hL1 : (∫ x,K x ∂ρ)≤M*E := by
    have hL10 : 0≤∫ x,K x ∂ρ := integral_nonneg (fun _ => abs_nonneg _)
    apply (sq_le_sq₀ hL10 (mul_nonneg hM hE)).mp
    rw [mul_pow]
    exact hCS.trans (mul_le_mul hMass hErr hL20 (sq_nonneg M))
  have hLeft : Integrable (fun x => R x*Real.sqrt (a x*b x)) ρ := by
    apply (integrable_const (1:ℝ)).mono' (hRM.mul
      (Real.continuous_sqrt.measurable.comp (haM.mul hbM))).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x => by
      change ‖R x*Real.sqrt (a x*b x)‖≤1
      have hh := fullResidual_bounds (a x) (b x) (c x) δ (ha x) (ha1 x) (hb x) (hb1 x) (hc x)
          (hc1 x) hδ hδ1
      have h0 : 0≤R x := by rw [hR];exact hh.1
      have h1 : R x≤1 := by rw [hR];exact hh.2
      rw [Real.norm_of_nonneg (mul_nonneg h0 (Real.sqrt_nonneg _))]
      simpa using mul_le_mul h1 (hAB x) (Real.sqrt_nonneg _) (by norm_num : (0:ℝ)≤1))
  have hpoint (x : Y) : R x*Real.sqrt (a x*b x)≤2*K x+Real.sqrt δ := by
    rw [hR,mul_comm]
    exact full_root_weighted_scalar (a x) (b x) (c x) δ (ha x) (ha1 x) (hb x) (hb1 x) (hc x)
        (hc1 x) hδ hδ1
  calc
    _≤∫ x,2*K x+Real.sqrt δ ∂ρ :=
        integral_mono hLeft ((hKI.const_mul (2:ℝ)).add (integrable_const _)) hpoint
    _=2*(∫ x,K x ∂ρ)+ρ.real Set.univ*Real.sqrt δ := by
      rw [integral_add (hKI.const_mul _)
          (integrable_const _),integral_const_mul,integral_const,smul_eq_mul]
    _≤_ := by linarith [mul_le_mul_of_nonneg_right hMass (Real.sqrt_nonneg δ),hL1]

end RootSelf
end FourierRootCovariance

end
end FourierBank
