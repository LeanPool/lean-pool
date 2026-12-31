/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierRootMixture
public import LeanPool.BeurlingHelson.RelativeSelector

/-! # Capped and homogeneous tests for hierarchical mixtures -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierActualHierarchy
open MeasureTheory WeakMeasureCore WeakVarianceCore RelativeSelector RelativeMeasureEntropy
    FourierRelativeHierarchy
open scoped BigOperators
variable {X τ : Type*} [MeasurableSpace X] [Fintype τ]
variable (μ : Measure X) [IsFiniteMeasure μ]

/-- Every bounded measurable `h` with `∫ ‖h‖^2 ≤ M` has `p`-averaged squared pairing with the family
`v` at most `V`. -/
def cappedTest (p : τ → ℝ) (v : τ → X → ℂ) (M V : ℝ) : Prop :=
  ∀ h : X→ℂ, Measurable h → (∃ C : ℝ,0≤C ∧ ∀ x,‖h x‖≤C) →
  (∫ x,‖h x‖^2 ∂μ)≤M → ∑ t,p t*‖mlin μ h (v t)‖^2≤V

/-- For every bounded measurable `h`, the `p`-averaged squared pairing with `v` is at most `V / M *
∫ ‖h‖^2`. -/
def homogeneousTest (p : τ → ℝ) (v : τ → X → ℂ) (M V : ℝ) : Prop :=
  ∀ h : X→ℂ, Measurable h → (∃ C : ℝ,0≤C ∧ ∀ x,‖h x‖≤C) →
  ∑ t,p t*‖mlin μ h (v t)‖^2≤V/M*(∫ x,‖h x‖^2 ∂μ)

theorem bounded_complex_integrable (h : X → ℂ) (C : ℝ) (hm : Measurable h) (hb : ∀ x, ‖h x‖ ≤ C) :
    Integrable h μ := (integrable_const C).mono' hm.aestronglyMeasurable
        (Filter.Eventually.of_forall hb)

theorem norm_square_integrable (h : X → ℂ) (C : ℝ) (hC : 0 ≤ C) (hm : Measurable h)
    (hb : ∀ x, ‖h x‖ ≤ C) :
    Integrable (fun x=>‖h x‖^2) μ :=
  (integrable_const (C^2)).mono' (hm.norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall
        (fun x=>by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact (sq_le_sq₀ (norm_nonneg _) hC).mpr
              (hb x)))

theorem capped_to_homogeneous (p : τ → ℝ) (v : τ → X → ℂ) (M V : ℝ)
    (hM : 0 < M) (hc : cappedTest μ p v M V) : homogeneousTest μ p v M V := by
  intro h hm hb
  obtain ⟨C,hC,hCb⟩:=hb
  let e:=∫ x,‖h x‖^2 ∂μ
  have he0 : 0≤e:=integral_nonneg (fun _=>sq_nonneg _)
  by_cases he : e=0
  · have hz : (fun x=>‖h x‖^2)=ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _=>sq_nonneg _)
          (norm_square_integrable μ h C hC hm hCb)).mp he
    have heq (t : τ) : mlin μ h (v t)=0 := by
      unfold mlin
      have hZ : (fun x=>h x*v t x)=ᵐ[μ] (fun _=>0) := by
        filter_upwards [hz] with x hx
        have hh : h x=0:=norm_eq_zero.mp (by simpa using sq_eq_zero_iff.mp hx)
        simp [hh]
      rw [integral_congr_ae hZ,integral_zero]
    have hh : (∑ t,p t*‖mlin μ h (v t)‖^2)=0 := by simp [heq]
    rw [hh]
    change 0≤V/M*e
    rw [he,mul_zero]
  · have hepos : 0<e:=lt_of_le_of_ne he0 (Ne.symm he)
    let c:=Real.sqrt (M/e)
    have hcpos : 0<c:=Real.sqrt_pos.2 (div_pos hM hepos)
    have hc2 : c^2=M/e:=Real.sq_sqrt (div_nonneg hM.le he0)
    let g : X→ℂ:=fun x=>(c:ℂ)*h x
    have hgm : Measurable g:=measurable_const.mul hm
    have hgb (x : X):‖g x‖≤c*C:=by
      unfold g
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hcpos.le]
      exact mul_le_mul_of_nonneg_left (hCb x) hcpos.le
    have hg2 : (∫ x,‖g x‖^2 ∂μ)=M := by
      have heq : (fun x=>‖g x‖^2)=fun x=>c^2*‖h x‖^2:=by
        funext x
        unfold g
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hcpos.le,mul_pow]
      rw [heq,integral_const_mul]
      change c^2*e=M
      rw [hc2,div_mul_cancel₀ _ he]
    have hV := hc g hgm ⟨c*C,mul_nonneg hcpos.le hC,hgb⟩ hg2.le
    have heq (t : τ):mlin μ g (v t)=(c:ℂ)*mlin μ h (v t) := by
      unfold mlin g
      rw [←integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x=>by ring)
    simp only [heq,norm_mul,Complex.norm_real,Real.norm_of_nonneg hcpos.le,mul_pow] at hV
    have heq' : (∑ t,p t*(c^2*‖mlin μ h (v t)‖^2))=c^2*(∑ t,p t*‖mlin μ h (v t)‖^2):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    rw [heq',hc2] at hV
    change (∑ t,p t*‖mlin μ h (v t)‖^2)≤V/M*e
    have hV' : (∑ t,p t*‖mlin μ h (v t)‖^2)≤V/(M/e) :=
        (le_div_iff₀ (div_pos hM hepos)).2 (by rw [mul_comm]; exact hV)
    calc
      _≤V/(M/e):=hV'
      _=_:=by field_simp

omit [IsFiniteMeasure μ] in
theorem homogeneous_to_capped (p : τ → ℝ) (v : τ → X → ℂ) (M V : ℝ)
    (hM : 0 < M) (hV : 0 ≤ V) (h : homogeneousTest μ p v M V) : cappedTest μ p v M V := by
  intro f hfm hfb hf2
  exact (h f hfm hfb).trans
      ((mul_le_mul_of_nonneg_left hf2 (div_nonneg hV hM.le)).trans_eq (div_mul_cancel₀ _ hM.ne'))

theorem relative_homogeneous (p : τ → ℝ) (a : τ → X → ℝ) (M V : ℝ)
    (hM : 0 < M) (h : relWeakComplex μ p a M V) :
    homogeneousTest μ p (fun t x=>(vdev p a t x:ℂ)) M V :=
  capped_to_homogeneous μ p _ M V hM h

section Conditional
variable {σ : Type*} [Fintype σ]

omit [MeasurableSpace X] in
theorem flattened_mean (q : σ → ℝ) (p : σ → τ → ℝ) (a : σ → τ → X → ℝ) (x : X) :
    rmean (joint q p) (fun st : σ×τ => a st.1 st.2) x =
      rmean q (fun s=>rmean (p s) (a s)) x := by
  unfold rmean weightedMaskMean joint
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  ring

omit [MeasurableSpace X] in
theorem relativeCenter_eq_dev (w z : ℝ) : relativeCenter w z=dev z w := by
  by_cases hw:w=0
  · simp [relativeCenter,dev,hw]
  · simp [relativeCenter,dev,hw]

omit [MeasurableSpace X] in
theorem active_child_center (q : σ → ℝ) (p : σ → τ → ℝ) (a : σ → τ → X → ℝ)
    (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1)
    (hp : ∀ s t, 0 ≤ p s t) (hp1 : ∀ s, ∑ t, p s t = 1)
    (ha : ∀ s t x, 0 ≤ a s t x ∧ a s t x ≤ 1)
    (s : σ) (t : τ) (x : X) (hqs : 0 < q s) (hpt : 0 < p s t) :
    vdev (joint q p) (fun st : σ×τ=>a st.1 st.2) (s,t) x =
      Real.sqrt (rmean (p s) (a s) x/rmean q (fun s=>rmean (p s) (a s)) x)*vdev (p s) (a s) t x+
        vdev q (fun s=>rmean (p s) (a s)) s x := by
  let u : σ→X→ℝ:=fun s=>rmean (p s) (a s)
  let w := rmean q u
  have hu (s : σ) (x : X) : 0≤u s x ∧ u s x≤1:=rmean_bounds (p s) (a s) (hp s) (hp1 s) (ha s) x
  have hw := rmean_bounds q u hq hq1 hu x
  have hwu (hz : w x=0) : u s x=0 := by
    have hh:=rmean_dom q u hq hu s x
    change q s*u s x≤w x at hh
    rw [hz] at hh
    by_contra hne
    exact (not_lt_of_ge hh) (mul_pos hqs (lt_of_le_of_ne (hu s x).1 (Ne.symm hne)))
  have huz (hz : u s x=0) : a s t x=0 := by
    have hh:=rmean_dom (p s) (a s) (hp s) (ha s) t x
    change p s t*a s t x≤u s x at hh
    rw [hz] at hh
    by_contra hne
    exact (not_lt_of_ge hh) (mul_pos hpt (lt_of_le_of_ne (ha s t x).1 (Ne.symm hne)))
  have hj : joint q p (s,t)≠0 := mul_ne_zero hqs.ne' hpt.ne'
  rw [vdev,ite_eq_right hj,flattened_mean]
  change dev (a s t x) (w x)=Real.sqrt (u s x/w x)*vdev (p s) (a s) t x+vdev q u s x
  rw [vdev,ite_eq_right hpt.ne',vdev,ite_eq_right hqs.ne']
  simp only [←relativeCenter_eq_dev]
  exact relative_center_comp (w x) (u s x) (a s t x) hw.1 (hu s x).1 hwu huz

theorem complex_vdev_integrable (p : τ → ℝ) (a : τ → X → ℝ) (h : X → ℂ) (C : ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (ha : ∀ t x, 0 ≤ a t x ∧ a t x ≤ 1)
    (ham : ∀ t, Measurable (a t)) (hm : Measurable h) (hC : 0 ≤ C) (hb : ∀ x, ‖h x‖ ≤ C) (t : τ) :
    Integrable (fun x=>h x*(vdev p a t x:ℂ)) μ := by
  apply bounded_complex_integrable μ _ (C*(1/p t+1))
      (hm.mul (Complex.continuous_ofReal.measurable.comp (vdev_measurable p a ham t)))
  intro x
  change ‖h x*(vdev p a t x:ℂ)‖≤C*(1/p t+1)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (hb x) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (vdev_bound p a hp hp1 ha t x) hC)

theorem complex_vdev_center (p : τ → ℝ) (a : τ → X → ℝ) (h : X → ℂ) (C : ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (ha : ∀ t x, 0 ≤ a t x ∧ a t x ≤ 1)
    (ham : ∀ t, Measurable (a t)) (hm : Measurable h) (hC : 0 ≤ C) (hb : ∀ x, ‖h x‖ ≤ C) :
    ∑ t,(p t:ℂ)*mlin μ h (fun x=>(vdev p a t x:ℂ))=0 := by
  unfold mlin
  simp_rw [←integral_const_mul]
  rw [←integral_finsetSum]
  · have he : (fun x=>∑ t,(p t:ℂ)*(h x*(vdev p a t x:ℂ)))=fun _=>0 := by
      funext x
      calc
        _=h x*(∑ t,(p t:ℂ)*(vdev p a t x:ℂ)):=by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _
          ring
        _=0:=by
          simp_rw [←Complex.ofReal_mul]
          rw [←Complex.ofReal_sum,vdev_center p a hp1 x,Complex.ofReal_zero,mul_zero]
    rw [he,integral_zero]
  · exact fun t _=>(complex_vdev_integrable μ p a h C hp hp1 ha ham hm hC hb t).const_mul _

/-- The test `h` rescaled at `x` from the mean weight `rmean q u x` to `u s x`, and zero when `q s =
0`. -/
def relativeRescale (q : σ → ℝ) (u : σ → X → ℝ) (h : X → ℂ) (s : σ) (x : X) : ℂ :=
  if q s=0 then 0 else rescaledTest (rmean q u x) (u s x) (h x)

theorem relativeRescale_measurable (q : σ → ℝ) (u : σ → X → ℝ) (h : X → ℂ)
    (hum : ∀ s, Measurable (u s)) (hm : Measurable h) (s : σ) :
    Measurable (relativeRescale q u h s) := by
  by_cases hz:q s=0
  · have he : relativeRescale q u h s=fun _=>0:=by funext x;simp [relativeRescale,hz]
    rw [he]
    exact measurable_const
  · have he : relativeRescale q u h s=fun x=>(Real.sqrt (u s x/rmean q u x):ℂ)*h x:=by
      funext x;simp [relativeRescale,hz,rescaledTest]
    rw [he]
    exact (Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp
      ((hum s).div (rmean_measurable q u hum)))).mul hm

omit [MeasurableSpace X] in
theorem relativeRescale_bound (q : σ → ℝ) (u : σ → X → ℝ) (h : X → ℂ) (C : ℝ)
    (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1) (hu : ∀ s x, 0 ≤ u s x ∧ u s x ≤ 1)
    (hb : ∀ x, ‖h x‖ ≤ C) (s : σ) (x : X) :
    ‖relativeRescale q u h s x‖≤Real.sqrt (1/q s)*C := by
  by_cases hz : q s=0
  · simp [relativeRescale,hz]
  · rw [relativeRescale,ite_eq_right hz,rescaledTest,norm_mul,Complex.norm_real,Real.norm_of_nonneg
        (Real.sqrt_nonneg _)]
    have hw := rmean_bounds q u hq hq1 hu x
    have hrat : u s x/rmean q u x≤1/q s := by
      by_cases hz' : rmean q u x=0
      · simp [hz',inv_nonneg.mpr (hq s)]
      · have hwpos : 0<rmean q u x:=lt_of_le_of_ne hw.1 (Ne.symm hz')
        have hqpos : 0<q s:=lt_of_le_of_ne (hq s) (Ne.symm hz)
        apply (div_le_div_iff₀ hwpos hqpos).2
        simpa [mul_comm] using rmean_dom q u hq hu s x
    exact mul_le_mul (Real.sqrt_le_sqrt hrat) (hb x) (norm_nonneg _) (Real.sqrt_nonneg _)

theorem relativeRescale_energy (q : σ → ℝ) (u : σ → X → ℝ) (h : X → ℂ) (C : ℝ)
    (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1) (hu : ∀ s x, 0 ≤ u s x ∧ u s x ≤ 1)
    (hum : ∀ s, Measurable (u s)) (hm : Measurable h) (hC : 0 ≤ C) (hb : ∀ x, ‖h x‖ ≤ C) :
    ∑ s,q s*(∫ x,‖relativeRescale q u h s x‖^2 ∂μ)≤∫ x,‖h x‖^2 ∂μ := by
  have hI (s : σ) := norm_square_integrable μ (relativeRescale q u h s) (Real.sqrt (1/q s)*C)
    (mul_nonneg (Real.sqrt_nonneg _) hC) (relativeRescale_measurable q u h hum hm s)
      (relativeRescale_bound q u h C hq hq1 hu hb s)
  have hpoint (x : X) : (∑ s,q s*‖relativeRescale q u h s x‖^2)≤‖h x‖^2 := by
    have he : (∑ s,q s*‖relativeRescale q u h s x‖^2)=
        ∑ s,q s*‖rescaledTest (rmean q u x) (u s x) (h x)‖^2:=by
      apply Finset.sum_congr rfl
      intro s _
      by_cases hz:q s=0
      · simp [hz]
      · simp [relativeRescale,hz]
    rw [he]
    exact rescaled_test_budget Finset.univ q (fun s=>u s x) (rmean q u x) (h x)
      (rmean_bounds q u hq hq1 hu x).1 (fun s _=>(hu s x).1) rfl
  have hSumI : Integrable (fun x=>∑ s,q s*‖relativeRescale q u h s x‖^2) μ:=
    integrable_finsetSum _ (fun s _=>(hI s).const_mul _)
  have h := integral_mono hSumI (norm_square_integrable μ h C hC hm hb) hpoint
  rw [integral_finsetSum _ (fun s _=>(hI s).const_mul _)] at h
  simpa only [integral_const_mul] using h

theorem actual_relative_composition (q : σ → ℝ) (p : σ → τ → ℝ) (a : σ → τ → X → ℝ) (M V W : ℝ)
    (hM : 0 < M) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1) (hp : ∀ s t, 0 ≤ p s t) (hp1 : ∀ s, ∑ t, p s t = 1)
    (ham : ∀ s t, Measurable (a s t)) (ha : ∀ s t x, 0 ≤ a s t x ∧ a s t x ≤ 1)
    (hwithin : ∀ s, relWeakComplex μ (p s) (a s) M V)
    (hbetween : relWeakComplex μ q (fun s => rmean (p s) (a s)) M W) :
    relWeakComplex μ (joint q p) (fun st : σ×τ=>a st.1 st.2) M (V+W) := by
  have hwithin' (s : σ) := relative_homogeneous μ (p s) (a s) M V hM (hwithin s)
  have hbetween' := relative_homogeneous μ q (fun s=>rmean (p s) (a s)) M W hM hbetween
  apply homogeneous_to_capped μ _ (fun st x=>(vdev (joint q p) (fun st : σ×τ=>a st.1 st.2) st x:ℂ))
      M (V+W) hM (add_nonneg hV hW)
  intro h hm hhb
  obtain ⟨C,hC,hb⟩:=hhb
  let u : σ→X→ℝ:=fun s=>rmean (p s) (a s)
  let g : σ→X→ℂ:=relativeRescale q u h
  let A : σ→τ→ℂ:=fun s t=>mlin μ (g s) (fun x=>(vdev (p s) (a s) t x:ℂ))
  let B : σ→ℂ:=fun s=>mlin μ h (fun x=>(vdev q u s x:ℂ))
  let Z : σ×τ→ℂ:=fun st=>mlin μ h (fun x=>(vdev (joint q p) (fun st : σ×τ=>a st.1 st.2) st x:ℂ))
  have hu (s : σ) (x : X):0≤u s x ∧ u s x≤1:=rmean_bounds (p s) (a s) (hp s) (hp1 s) (ha s) x
  have hum (s : σ):Measurable (u s):=rmean_measurable (p s) (a s) (ham s)
  have hgm (s : σ):Measurable (g s):=relativeRescale_measurable q u h hum hm s
  have hgb (s : σ) (x : X):‖g s x‖≤Real.sqrt (1/q s)*C:=relativeRescale_bound q u h C hq hq1 hu
      hb s x
  have hgC (s : σ):0≤Real.sqrt (1/q s)*C:=mul_nonneg (Real.sqrt_nonneg _) hC
  have hZ (s : σ) (t : τ) (hqs : 0<q s) (hpt : 0<p s t) : Z (s,t)=A s t+B s := by
    have hpoint (x : X) : h x*(vdev (joint q p) (fun st : σ×τ=>a st.1 st.2) (s,t) x:ℂ) =
        g s x*(vdev (p s) (a s) t x:ℂ)+h x*(vdev q u s x:ℂ) := by
      rw [active_child_center q p a hq hq1 hp hp1 ha s t x hqs hpt]
      unfold g relativeRescale
      rw [ite_eq_right hqs.ne']
      unfold rescaledTest u
      push_cast
      ring
    have hI := complex_vdev_integrable μ (p s) (a s) (g s) _ (hp s) (hp1 s) (ha s) (ham s) (hgm s)
        (hgC s) (hgb s) t
    have hJ := complex_vdev_integrable μ q u h C hq hq1 hu hum hm hC hb s
    unfold Z A B mlin
    rw [show (fun x=>h x*(vdev (joint q p) (fun st : σ×τ=>a st.1 st.2) (s,t) x:ℂ))=
      (fun x=>g s x*(vdev (p s) (a s) t x:ℂ)+h x*(vdev q u s x:ℂ)) from funext hpoint]
    exact integral_add hI hJ
  have hflat : (∑ st : σ×τ,joint q p st*‖Z st‖^2)=
      ∑ s,q s*(∑ t,p s t*‖A s t+B s‖^2) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    by_cases hs:q s=0
    · simp [joint,hs]
    · by_cases ht:p s t=0
      · simp [joint,ht]
      · rw [hZ s t (lt_of_le_of_ne (hq s) (Ne.symm hs)) (lt_of_le_of_ne (hp s t) (Ne.symm ht))]
        unfold joint
        ring
  have hcenter (s : σ) : ∑ t,(p s t:ℂ)*A s t=0 :=
    complex_vdev_center μ (p s) (a s) (g s) _ (hp s) (hp1 s) (ha s) (ham s) (hgm s) (hgC s) (hgb s)
  have htvar : (∑ s,q s*(∑ t,p s t*‖A s t+B s‖^2))=
      (∑ s,q s*(∑ t,p s t*‖A s t‖^2))+∑ s,q s*‖B s‖^2 :=
    finite_conditional_variance Finset.univ (fun _=>Finset.univ) q p A B (fun s _=>hp1 s)
        (fun s _=>hcenter s)
  have hsumwithin : (∑ s,q s*(∑ t,p s t*‖A s t‖^2))≤V/M*(∫ x,‖h x‖^2 ∂μ) := by
    calc
      _≤∑ s,q s*(V/M*(∫ x,‖g s x‖^2 ∂μ)):=Finset.sum_le_sum (fun s _=>
        mul_le_mul_of_nonneg_left (hwithin' s (g s) (hgm s) ⟨_,hgC s,hgb s⟩) (hq s))
      _=V/M*(∑ s,q s*(∫ x,‖g s x‖^2 ∂μ)):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        ring
      _≤_:=mul_le_mul_of_nonneg_left (relativeRescale_energy μ q u h C hq hq1 hu hum hm hC hb)
          (div_nonneg hV hM.le)
  have hsumout : (∑ s,q s*‖B s‖^2)≤W/M*(∫ x,‖h x‖^2 ∂μ):=hbetween' h hm ⟨C,hC,hb⟩
  change (∑ st : σ×τ,joint q p st*‖Z st‖^2)≤_
  rw [hflat,htvar]
  linarith only [hsumwithin,hsumout,show V/M*(∫ x,‖h x‖^2 ∂μ)+W/M*(∫ x,‖h x‖^2 ∂μ)=
    (V+W)/M*(∫ x,‖h x‖^2 ∂μ) by ring]

end Conditional
section Support
open FourierRootMixture
omit [MeasurableSpace X] in
theorem active_sum (p : τ → ℝ) (f : τ → ℝ) (hp : ∀ t, 0 ≤ p t) :
    (∑ t : {t // 0<p t},p t.val*f t.val)=∑ t,p t*f t := by
  classical
  have he := Finset.sum_subtype_eq_sum_filter (s:=Finset.univ) (fun t=>p t*f t) (p:=fun t=>0<p t)
  rw [Finset.sum_filter] at he
  have huniv : Finset.subtype (fun t=>0<p t) (Finset.univ : Finset τ)=Finset.univ:=by ext t;simp
  rw [huniv] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro t _
  by_cases hz:0<p t
  · simp [hz]
  · have hpz : p t=0:=le_antisymm (le_of_not_gt hz) (hp t)
    simp [hpz]

theorem actual_zero_weight_root_mixture (p : τ → ℝ) (w : τ → X → ℝ) (d : X × X → X) (A β M : ℝ)
    (hA : 0 ≤ A) (hβ : 0 ≤ β)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (hM : 0 < M) (hμ : μ.real Set.univ ≤ M)
    (hd : Measurable d) (hwm : ∀ t, Measurable (w t))
    (hw : ∀ t x, 0 ≤ w t x) (hw1 : ∀ t x, w t x ≤ 1)
    (hprim : ∀ t, (∫ xy : X × X, (Real.sqrt (w t (d xy)) -
      Real.sqrt (w t xy.1 * w t xy.2)) ^ 2 ∂μ.prod μ) ≤ A ^ 2)
    (hrel : relWeakComplex μ p w M (β ^ 2)) :
    (∫ xy : X×X,(Real.sqrt (rmean p w (d xy))-
      Real.sqrt (rmean p w xy.1*rmean p w xy.2))^2 ∂μ.prod μ)≤(A+β)^2 := by
  classical
  let pp : {t // 0<p t}→ℝ:=fun t=>p t.val
  let ww : {t // 0<p t}→X→ℝ:=fun t=>w t.val
  have hp1' : ∑ t,pp t=1:=by
    have h:=active_sum p (fun _=>1) hp
    simpa [pp,hp1] using h
  have hmean (x : X) : meanMask pp ww x=rmean p w x:=active_sum p (fun t=>w t x) hp
  have hdev (t : {t // 0<p t}) (x : X) : normalized pp ww t x=vdev p w t.val x:=by
    unfold normalized
    rw [hmean]
    simp only [vdev,ite_eq_right t.property.ne',←relativeCenter_eq_dev]
    rfl
  have hstrong := relative_homogeneous μ p w M (β^2) hM hrel
  have hstr' : ∀ h : X→ℂ,Measurable h→(∃ C : ℝ,∀ x,‖h x‖≤C)→
      ∑ s,pp s*‖mlin μ h (fun x=>(normalized pp ww s x:ℂ))‖^2≤β^2/M*(∫ x,‖h x‖^2 ∂μ) := by
    intro h hhm hhb
    obtain ⟨C,hC⟩:=hhb
    have he (s : {t // 0<p t}) : (fun x=>(normalized pp ww s x:ℂ))=fun x=>(vdev p w s.val x:ℂ):=by
      funext x
      rw [hdev]
    simp only [he,pp]
    rw [active_sum p (fun s=>‖mlin μ h (fun x=>(vdev p w s x:ℂ))‖^2) hp]
    exact hstrong h hhm ⟨max C 0,le_max_right _ _,fun x=>(hC x).trans (le_max_left _ _)⟩
  have h := full_primitive_root_HS μ pp ww d A β M hA hβ (fun t=>t.property) hp1' hM hμ hd
    (fun t=>hwm t.val) (fun t=>hw t.val) (fun t=>hw1 t.val) (fun t=>hprim t.val) hstr'
  simpa only [hmean] using h

section ActualFourier
open FourierMeasureTransfer FourierRootCovariance FourierMeasureSelfCharge

theorem actual_zero_weight_square_mask {ι : Type*} [Fintype ι] (ν : Measure ℝ) [IsFiniteMeasure ν]
    (p : τ → ℝ) (q : τ → ι → ℝ) (s : τ → ι → ℝ) (α β M : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hM : 0 < M) (hν : ν.real Set.univ ≤ M)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (hq : ∀ t i, 0 ≤ q t i) (hq1 : ∀ t, ∑ i, q t i = 1)
    (hweak : ∀ t, mweak ν (q t) (fun i => χ (s t i)) (α ^ 2))
    (hrel : relWeakComplex ν p (fun t x => ‖witnessMean (q t) (s t) x‖ ^ 2) M (β ^ 2)) :
    rootErrorEnergy ν (rmean p (fun t x=>‖witnessMean (q t) (s t) x‖^2))≤(2*α+β)^2 := by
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
  have hprim (t : τ) := witness_square_root_energy ν (q t) (s t) α (hq t) (hq1 t) (hweak t)
  exact actual_zero_weight_root_mixture ν p w (fun xy : ℝ×ℝ=>xy.1-xy.2) (2*α) β M
    (by positivity) hβ hp hp1 hM hν (measurable_fst.sub measurable_snd) hwm hw hw1 hprim hrel

theorem actual_hierarchy_self_bound {ι : Type*} [Fintype ι] (ν : Measure ℝ) [IsFiniteMeasure ν]
    (p : τ → ℝ) (q : τ → ι → ℝ) (s : τ → ι → ℝ) (α β M δ : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hM : 0 < M) (hν : ν.real Set.univ ≤ M)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (hq : ∀ t i, 0 ≤ q t i) (hq1 : ∀ t, ∑ i, q t i = 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hweak : ∀ t, mweak ν (q t) (fun i => χ (s t i)) (α ^ 2))
    (hrel : relWeakComplex ν p (fun t x => ‖witnessMean (q t) (s t) x‖ ^ 2) M (β ^ 2)) :
    let w:=rmean p (fun t x=>‖witnessMean (q t) (s t) x‖^2)
    rootNovelty ν (fun xy=>fullResidual (w xy.1) (w xy.2) (w (xy.1-xy.2)) δ)
      (fun x=>Real.sqrt (w x))≤M^2*Real.sqrt δ+2*M*(2*α+β) := by
  let a : τ→ℝ→ℝ:=fun t x=>‖witnessMean (q t) (s t) x‖^2
  let w:=rmean p a
  have haC (t : τ) : Continuous (a t) := by
    unfold a
    apply Continuous.pow _ 2
    apply Continuous.norm
    unfold witnessMean vecMean cmean
    exact continuous_finsetSum _ (fun i _=>continuous_const.mul (by unfold χ;fun_prop))
  have hC : Continuous w := by
      unfold w rmean weightedMaskMean
      exact continuous_finsetSum _ (fun t _=>continuous_const.mul (haC t))
  have ha (t : τ) (x : ℝ):0≤a t x ∧ a t x≤1:= by
    refine ⟨sq_nonneg _,?_⟩
    have h:=vecMean_bound (q t) (fun i=>χ (s t i)) (hq t) (hq1 t) (fun _ _=>(χ_norm _ _).le) x
    change ‖witnessMean (q t) (s t) x‖≤1 at h
    exact pow_le_one₀ (norm_nonneg _) h
  have hw (x : ℝ) := rmean_bounds p a hp hp1 ha x
  have h := actual_zero_weight_square_mask ν p q s α β M hα hβ hM hν hp hp1 hq hq1 hweak hrel
  exact actual_root_self_charge ν w M δ (2*α+β) hν hM.le (by positivity) hC (fun x=>(hw x).1)
    (fun x=>(hw x).2) hδ hδ1 h

end ActualFourier
end Support
end FourierActualHierarchy

end
end FourierBank
