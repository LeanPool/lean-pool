/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierRootCovariance
public import LeanPool.BeurlingHelson.RelativeHierarchy

/-! # Normalized deviations of mask mixtures -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierRootMixture
open MeasureTheory FourierRootCovariance FourierRelativeHierarchy WeakMeasureCore
open scoped BigOperators
variable {X τ : Type*} [MeasurableSpace X] [Fintype τ]
variable (μ : Measure X) [IsFiniteMeasure μ]

/-- The `p`-weighted average of the masks `w t` at `x`. -/
def meanMask (p : τ → ℝ) (w : τ → X → ℝ) (x : X) : ℝ := ∑ t,p t*w t x

/-- The `p`-average of the products `w t x * w t y`. -/
def pairMean (p : τ → ℝ) (w : τ → X → ℝ) (x y : X) : ℝ := ∑ t,p t*w t x*w t y

/-- The deviation of `w t` from the mean mask, divided by the square root of the mean. -/
def normalized (p : τ → ℝ) (w : τ → X → ℝ) (t : τ) (x : X) : ℝ :=
  (w t x-meanMask p w x)/Real.sqrt (meanMask p w x)

omit [MeasurableSpace X] in
theorem mean_bounds (p : τ → ℝ) (w : τ → X → ℝ) (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hw : ∀ t x, 0 ≤ w t x) (hw1 : ∀ t x, w t x ≤ 1) (x : X) :
    0≤meanMask p w x ∧ meanMask p w x≤1 := by
  constructor
  · exact Finset.sum_nonneg (fun t _=>mul_nonneg (hp t) (hw t x))
  · unfold meanMask
    calc
      _≤∑ t,p t:=Finset.sum_le_sum
          (fun t _=>by simpa using mul_le_mul_of_nonneg_left (hw1 t x) (hp t))
      _=1:=hp1

omit [MeasurableSpace X] in
theorem pair_bounds (p : τ → ℝ) (w : τ → X → ℝ) (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hw : ∀ t x, 0 ≤ w t x) (hw1 : ∀ t x, w t x ≤ 1) (x y : X) :
    0≤pairMean p w x y ∧ pairMean p w x y≤1 := by
  constructor
  · exact Finset.sum_nonneg (fun t _=>mul_nonneg (mul_nonneg (hp t) (hw t x)) (hw t y))
  · unfold pairMean
    calc
      _≤∑ t,p t:=Finset.sum_le_sum (fun t _=>by
        rw [mul_assoc]
        have h : w t x*w t y≤1 := by
            simpa using mul_le_mul (hw1 t x) (hw1 t y) (hw t y)
              (show (0:ℝ)≤1 by norm_num)
        exact (mul_le_mul_of_nonneg_left h (hp t)).trans (by rw [mul_one]))
      _=1:=hp1

omit [MeasurableSpace X] in
theorem weighted_mask_le_mean (p : τ → ℝ) (w : τ → X → ℝ) (hp : ∀ t, 0 ≤ p t)
    (hw : ∀ t x, 0 ≤ w t x) (t : τ) (x : X) : p t*w t x≤meanMask p w x := by
  classical
  exact Finset.single_le_sum (fun i _=>mul_nonneg (hp i) (hw i x)) (Finset.mem_univ t)

omit [MeasurableSpace X] in
theorem normalized_bound (p : τ → ℝ) (w : τ → X → ℝ) (hp : ∀ t, 0 < p t) (hp1 : ∑ t, p t = 1)
    (hw : ∀ t x, 0 ≤ w t x) (hw1 : ∀ t x, w t x ≤ 1) (t : τ) (x : X) :
    |normalized p w t x|≤1/p t+1 := by
  let m:=meanMask p w x
  have hm:=mean_bounds p w (fun t=>(hp t).le) hp1 hw hw1 x
  have hm1 : 0≤m ∧ m≤1:=hm
  have hz:=weighted_mask_le_mean p w (fun t=>(hp t).le) hw t x
  change p t*w t x≤m at hz
  by_cases h0:m=0
  · change |(w t x-m)/Real.sqrt m|≤1/p t+1
    rw [h0]
    simp
    linarith [inv_nonneg.mpr (hp t).le]
  · have hmpos : 0<m:=lt_of_le_of_ne hm1.1 (Ne.symm h0)
    have hs : 0<Real.sqrt m:=Real.sqrt_pos.2 hmpos
    have hs1 : Real.sqrt m≤1:=by simpa using Real.sqrt_le_sqrt hm1.2
    have hs2 : m≤Real.sqrt m:=by nlinarith [Real.sq_sqrt hm1.1,mul_le_mul_of_nonneg_right hs1 hs.le]
    unfold normalized
    change |(w t x-m)/Real.sqrt m|≤1/p t+1
    rw [abs_div,abs_of_pos hs]
    apply (div_le_iff₀ hs).2
    have hw' : w t x≤Real.sqrt m/p t := (le_div_iff₀ (hp t)).2 (by linarith)
    have htri : |w t x-m|≤w t x+m:=abs_le.mpr ⟨by linarith [hw t x],by linarith [hm1.1]⟩
    calc
      _≤w t x+m:=htri
      _≤Real.sqrt m/p t+Real.sqrt m:=add_le_add hw' hs2
      _=_:=by ring

omit [MeasurableSpace X] in
theorem centered_pair (p : τ → ℝ) (w : τ → X → ℝ) (hp1 : ∑ t, p t = 1) (x y : X) :
    (∑ t,p t*(w t x-meanMask p w x)*(w t y-meanMask p w y)) =
      pairMean p w x y-meanMask p w x*meanMask p w y := by
  let a:=meanMask p w x
  let b:=meanMask p w y
  have he : (∑ t,p t*(w t x-a)*(w t y-b)) =
      (∑ t,p t*w t x*w t y)-(∑ t,p t*w t x)*b-a*(∑ t,p t*w t y)+(∑ t,p t)*a*b := by
    rw [Finset.sum_mul,Finset.sum_mul,Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib,
        ←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    ring
  change (∑ t,p t*(w t x-a)*(w t y-b))=_
  rw [he,hp1]
  change pairMean p w x y-a*b-a*b+1*a*b=pairMean p w x y-a*b
  ring

omit [MeasurableSpace X] in
theorem normalized_pair (p : τ → ℝ) (w : τ → X → ℝ) (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hw : ∀ t x, 0 ≤ w t x) (hw1 : ∀ t x, w t x ≤ 1) (x y : X) :
    (∑ t,p t*normalized p w t x*normalized p w t y)=
      (pairMean p w x y-meanMask p w x*meanMask p w y)/Real.sqrt (meanMask p w x*meanMask p w y) :=
          by
  unfold normalized
  rw [Real.sqrt_mul (mean_bounds p w hp hp1 hw hw1 x).1]
  rw [←centered_pair p w hp1 x y,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_assoc,div_mul_div_comm,←mul_div_assoc,←mul_assoc]

omit [MeasurableSpace X] in
theorem pair_zero (p : τ → ℝ) (w : τ → X → ℝ) (hp : ∀ t, 0 < p t) (_hp1 : ∑ t, p t = 1)
    (hw : ∀ t x, 0 ≤ w t x) (_hw1 : ∀ t x, w t x ≤ 1) (x y : X)
    (hz : meanMask p w x * meanMask p w y = 0) :
    pairMean p w x y=0 := by
  have hzero (x : X) (t : τ) (hm : meanMask p w x=0) : w t x=0 := by
    have hh:=weighted_mask_le_mean p w (fun t=>(hp t).le) hw t x
    rw [hm] at hh
    by_contra hne
    have hpos : 0<w t x:=lt_of_le_of_ne (hw t x) (Ne.symm hne)
    exact (not_lt_of_ge hh) (mul_pos (hp t) hpos)
  rcases mul_eq_zero.mp hz with h|h
  · simp [pairMean,fun t=>hzero x t h]
  · simp [pairMean,fun t=>hzero y t h]

omit [MeasurableSpace X] in
theorem normalized_diag (p : τ → ℝ) (w : τ → X → ℝ) (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hw : ∀ t x, 0 ≤ w t x) (hw1 : ∀ t x, w t x ≤ 1) (x : X) :
    (∑ t,p t*(normalized p w t x)^2)≤1 := by
  simp only [pow_two,←mul_assoc]
  rw [normalized_pair p w hp hp1 hw hw1 x x]
  let a:=meanMask p w x
  have ha := mean_bounds p w hp hp1 hw hw1 x
  have ha' : 0≤a ∧ a≤1 := ha
  have hpair : pairMean p w x x≤a := by
    unfold pairMean a meanMask
    apply Finset.sum_le_sum
    intro t _
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hw1 t x) (mul_nonneg (hp t) (hw t x))
  change (pairMean p w x x-a*a)/Real.sqrt (a*a)≤1
  rw [←pow_two,Real.sqrt_sq ha'.1]
  by_cases hz : a=0
  · simp [hz]
  · apply (div_le_iff₀ (lt_of_le_of_ne ha'.1 (Ne.symm hz))).2
    nlinarith [sq_nonneg a]

theorem meanMask_measurable (p : τ → ℝ) (w : τ → X → ℝ) (hwm : ∀ t, Measurable (w t)) :
    Measurable (meanMask p w) := Finset.measurable_sum _ (fun t _=>measurable_const.mul (hwm t))

theorem pairMean_measurable (p : τ → ℝ) (w : τ → X → ℝ) (hwm : ∀ t, Measurable (w t)) :
    Measurable (fun xy : X×X=>pairMean p w xy.1 xy.2) :=
  Finset.measurable_sum _
      (fun t _=>(measurable_const.mul ((hwm t).comp measurable_fst)).mul
          ((hwm t).comp measurable_snd))

theorem normalized_measurable (p : τ → ℝ) (w : τ → X → ℝ) (hwm : ∀ t, Measurable (w t)) (t : τ) :
    Measurable (normalized p w t) :=
  ((hwm t).sub (meanMask_measurable p w hwm)).div
    (Real.continuous_sqrt.measurable.comp (meanMask_measurable p w hwm))

theorem normalized_root_HS (p : τ → ℝ) (w : τ → X → ℝ) (β M : ℝ)
    (hp : ∀ t, 0 < p t) (hp1 : ∑ t, p t = 1) (hM : 0 < M)
    (hμ : μ.real Set.univ ≤ M)
    (hwm : ∀ t, Measurable (w t)) (hw : ∀ t x, 0 ≤ w t x) (hw1 : ∀ t x, w t x ≤ 1)
    (hStrong : ∀ (h : X → ℂ), Measurable h → (∃ C : ℝ, ∀ x, ‖h x‖ ≤ C) →
      ∑ s, p s * ‖mlin μ h (fun x => (normalized p w s x : ℂ))‖ ^ 2 ≤
        β ^ 2 / M * (∫ x, ‖h x‖ ^ 2 ∂μ)) :
    (∫ xy : X×X,(Real.sqrt (pairMean p w xy.1 xy.2)-
      Real.sqrt (meanMask p w xy.1*meanMask p w xy.2))^2 ∂μ.prod μ)≤β^2 := by
  classical
  let v : τ→X→ℂ:=fun t x=>(normalized p w t x:ℂ)
  let B : ℝ:=∑ t,(1/p t+1)
  have hB : 0≤B :=
      Finset.sum_nonneg (fun t _=>add_nonneg (div_nonneg (by norm_num) (hp t).le) (by norm_num))
  have hvm (t : τ) : Measurable (v t) :=
    Complex.continuous_ofReal.measurable.comp (normalized_measurable p w hwm t)
  have hv (t : τ) (x : X) : ‖v t x‖≤B := by
    change ‖(normalized p w t x:ℂ)‖≤B
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (normalized_bound p w hp hp1 hw hw1 t x).trans
        (show 1/p t+1≤B from Finset.single_le_sum (f:=fun t=>1/p t+1)
      (fun s _=>add_nonneg (div_nonneg (by norm_num) (hp s).le) (by norm_num)) (Finset.mem_univ t))
  have hdiag (x : X) : ∑ t,p t*‖v t x‖^2≤1 := by
    simp only [v,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact normalized_diag p w (fun t=>(hp t).le) hp1 hw hw1 x
  have htrace := gram_trace_bound μ p v B M hμ (fun t=>(hp t).le) hB hvm hv hdiag
  have hHS := strong_weak_HS μ p v B β M hM (fun t=>(hp t).le) hp1 hB hvm hv htrace hStrong
  let F : X×X→ℝ:=fun xy=>Real.sqrt (pairMean p w xy.1 xy.2)-
      Real.sqrt (meanMask p w xy.1*meanMask p w xy.2)
  have hFm : Measurable F :=
      (Real.continuous_sqrt.measurable.comp (pairMean_measurable p w hwm)).sub
    (Real.continuous_sqrt.measurable.comp (((meanMask_measurable p w hwm).comp measurable_fst).mul
      ((meanMask_measurable p w hwm).comp measurable_snd)))
  have hFb (xy : X×X) : ‖F xy‖^2≤1 := by
    have a := pair_bounds p w (fun t=>(hp t).le) hp1 hw hw1 xy.1 xy.2
    have b := mean_bounds p w (fun t=>(hp t).le) hp1 hw hw1 xy.1
    have c := mean_bounds p w (fun t=>(hp t).le) hp1 hw hw1 xy.2
    have hbc : meanMask p w xy.1*meanMask p w xy.2≤1 := by
      simpa using mul_le_mul b.2 c.2 c.1 (show (0:ℝ)≤1 by norm_num)
    have hA : Real.sqrt (pairMean p w xy.1 xy.2)≤1:=by simpa using Real.sqrt_le_sqrt a.2
    have hB' : Real.sqrt (meanMask p w xy.1*meanMask p w xy.2)≤1:=by
        simpa using Real.sqrt_le_sqrt
          hbc
    have HH : ‖F xy‖≤1 := by
      rw [Real.norm_eq_abs]
      unfold F
      exact abs_le.mpr ⟨by linarith [Real.sqrt_nonneg (pairMean p w xy.1 xy.2)],
        by linarith [Real.sqrt_nonneg (meanMask p w xy.1*meanMask p w xy.2)]⟩
    nlinarith [norm_nonneg (F xy)]
  have hFI : Integrable (fun xy=>F xy^2) (μ.prod μ) :=
    (integrable_const (1:ℝ)).mono' (hFm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall
          (fun xy=>by simpa only [Real.norm_eq_abs,abs_pow,sq_abs] using hFb xy))
  have hKI : Integrable (fun xy : X×X=>‖gramKernel p v xy.1 xy.2‖^2) (μ.prod μ) := by
    apply (integrable_const ((B^2)^2)).mono'
        ((gramKernel_measurable p v hvm).norm.pow_const 2).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun xy=>by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (sq_le_sq₀ (norm_nonneg _) (sq_nonneg B)).mpr
        (gramKernel_bound p v (B:=B) (fun t=>(hp t).le) hp1 hB hv xy.1 xy.2))
  have hpoint (xy : X×X) : F xy^2≤‖gramKernel p v xy.1 xy.2‖^2 := by
    have he : gramKernel p v xy.1 xy.2 =
        ((∑ t,p t*normalized p w t xy.1*normalized p w t xy.2:ℝ):ℂ) := by
      unfold gramKernel v
      simp only [Complex.conj_ofReal,Complex.ofReal_sum,Complex.ofReal_mul]
    rw [he,Complex.norm_real,Real.norm_eq_abs,normalized_pair p w (fun t=>(hp t).le) hp1 hw hw1]
    rw [←sq_abs (F xy)]
    apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr
    exact normalized_covariance_root_difference _ _
        (pair_bounds p w (fun t=>(hp t).le) hp1 hw hw1 _ _).1
      (mul_nonneg (mean_bounds p w (fun t=>(hp t).le) hp1 hw hw1 _).1
        (mean_bounds p w (fun t=>(hp t).le) hp1 hw hw1 _).1)
      (pair_zero p w hp hp1 hw hw1 _ _)
  exact (integral_mono hFI hKI hpoint).trans hHS

theorem bounded_square_triangle {Y : Type*} [MeasurableSpace Y] (ρ : Measure Y) [IsFiniteMeasure ρ]
    (f g : Y → ℝ) (A B C : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfm : Measurable f) (hgm : Measurable g)
    (hf : ∀ x, ‖f x‖ ≤ C) (hg : ∀ x, ‖g x‖ ≤ C)
    (hf2 : ∫ x, (f x) ^ 2 ∂ρ ≤ A ^ 2) (hg2 : ∫ x, (g x) ^ 2 ∂ρ ≤ B ^ 2) :
    (∫ x,(f x+g x)^2 ∂ρ)≤(A+B)^2 := by
  have hflp : MemLp (fun x=>|f x|) (ENNReal.ofReal 2) ρ :=
    (memLp_top_of_bound ((continuous_abs.measurable.comp hfm).aestronglyMeasurable) C
        (Filter.Eventually.of_forall
      (fun x=>by simpa [Real.norm_eq_abs] using hf x))).mono_exponent le_top
  have hglp : MemLp (fun x=>|g x|) (ENNReal.ofReal 2) ρ :=
    (memLp_top_of_bound ((continuous_abs.measurable.comp hgm).aestronglyMeasurable) C
        (Filter.Eventually.of_forall
      (fun x=>by simpa [Real.norm_eq_abs] using hg x))).mono_exponent le_top
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=ρ) Real.HolderConjugate.two_two
    (f:=fun x=>|f x|) (g:=fun x=>|g x|) (Filter.Eventually.of_forall (fun x=>abs_nonneg (f x)))
    (Filter.Eventually.of_forall (fun x=>abs_nonneg (g x))) hflp hglp
  have hh' : (∫ x,|f x| * |g x| ∂ρ)≤Real.sqrt (∫ x,(f x)^2 ∂ρ)*Real.sqrt (∫ x,(g x)^2 ∂ρ) := by
    rw [←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at hh
    simpa only [Real.rpow_two,sq_abs] using hh
  have hfg : (∫ x,|f x| * |g x| ∂ρ)≤A*B := hh'.trans
    (mul_le_mul (by simpa only [Real.sqrt_sq hA] using Real.sqrt_le_sqrt hf2)
      (by simpa only [Real.sqrt_sq hB] using Real.sqrt_le_sqrt hg2) (Real.sqrt_nonneg _) hA)
  have hfI : Integrable (fun x=>f x^2) ρ :=
    (integrable_const (C^2)).mono' (hfm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x=>by
        rw [Real.norm_eq_abs,abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hf x) 2))
  have hgI : Integrable (fun x=>g x^2) ρ :=
    (integrable_const (C^2)).mono' (hgm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x=>by
        rw [Real.norm_eq_abs,abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hg x) 2))
  have hfgI : Integrable (fun x=>|f x| * |g x|) ρ :=
    (integrable_const (C*C)).mono'
        ((continuous_abs.measurable.comp hfm).mul
            (continuous_abs.measurable.comp hgm)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x=>by
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
        exact mul_le_mul (by simpa [Real.norm_eq_abs] using hf x)
            (by simpa [Real.norm_eq_abs] using hg x)
          (abs_nonneg _) ((norm_nonneg _).trans (hf x))))
  have hsumI : Integrable (fun x=>(f x+g x)^2) ρ :=
    (integrable_const ((2*C)^2)).mono' ((hfm.add hgm).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x=>by
        rw [Real.norm_eq_abs,abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (by
          have h := (norm_add_le (f x) (g x)).trans (add_le_add (hf x) (hg x))
          rw [Real.norm_eq_abs] at h
          linarith) 2))
  calc
    _≤∫ x,(f x)^2+2*(|f x| * |g x|)+(g x)^2 ∂ρ:=integral_mono hsumI
        ((hfI.add (hfgI.const_mul (2:ℝ))).add hgI)
      (fun x=>by nlinarith [le_abs_self (f x*g x),abs_mul (f x) (g x)])
    _=(∫ x,(f x)^2 ∂ρ)+2*(∫ x,|f x| * |g x| ∂ρ)+(∫ x,(g x)^2 ∂ρ):=by
      have hFI : Integrable (fun x=>f x^2+2*(|f x| * |g x|)) ρ := hfI.add (hfgI.const_mul (2:ℝ))
      have hGI : Integrable (fun x=>2*(|f x| * |g x|)) ρ := hfgI.const_mul (2:ℝ)
      rw [integral_add hFI hgI,integral_add hfI hGI,integral_const_mul]
    _≤_ := by nlinarith

theorem primitive_root_HS (p : τ → ℝ) (w : τ → X → ℝ) (d : X × X → X) (A : ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hd : Measurable d) (hwm : ∀ t, Measurable (w t))
    (hw : ∀ t x, 0 ≤ w t x) (hw1 : ∀ t x, w t x ≤ 1)
    (hprim : ∀ t, (∫ xy : X × X, (Real.sqrt (w t (d xy)) -
      Real.sqrt (w t xy.1 * w t xy.2)) ^ 2 ∂μ.prod μ) ≤ A ^ 2) :
    (∫ xy : X×X,(Real.sqrt (meanMask p w (d xy))-
      Real.sqrt (pairMean p w xy.1 xy.2))^2 ∂μ.prod μ)≤A^2 := by
  let F : X×X→ℝ := fun xy=>Real.sqrt (meanMask p w (d xy))-
      Real.sqrt (pairMean p w xy.1 xy.2)
  let U : τ→X×X→ℝ := fun t xy=>Real.sqrt (w t (d xy))-Real.sqrt (w t xy.1*w t xy.2)
  have diffsqrt (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (ha1 : a≤1) (hb1 : b≤1) :
      |Real.sqrt a-Real.sqrt b|≤1 := by
    have ha' : Real.sqrt a≤1:=by simpa using Real.sqrt_le_sqrt ha1
    have hb' : Real.sqrt b≤1:=by simpa using Real.sqrt_le_sqrt hb1
    exact abs_le.mpr ⟨by linarith [Real.sqrt_nonneg a],by linarith [Real.sqrt_nonneg b]⟩
  have hFm : Measurable F :=
    (Real.continuous_sqrt.measurable.comp ((meanMask_measurable p w hwm).comp hd)).sub
      (Real.continuous_sqrt.measurable.comp (pairMean_measurable p w hwm))
  have hUm (t : τ) : Measurable (U t) :=
    (Real.continuous_sqrt.measurable.comp ((hwm t).comp hd)).sub
      (Real.continuous_sqrt.measurable.comp
          (((hwm t).comp measurable_fst).mul ((hwm t).comp measurable_snd)))
  have hFb (xy : X×X) : ‖F xy‖≤1 := by
    rw [Real.norm_eq_abs]
    exact diffsqrt _ _ (mean_bounds p w hp hp1 hw hw1 _).1 (pair_bounds p w hp hp1 hw hw1 _ _).1
      (mean_bounds p w hp hp1 hw hw1 _).2 (pair_bounds p w hp hp1 hw hw1 _ _).2
  have hUb (t : τ) (xy : X×X) : ‖U t xy‖≤1 := by
    rw [Real.norm_eq_abs]
    exact diffsqrt _ _ (hw _ _) (mul_nonneg (hw _ _) (hw _ _)) (hw1 _ _)
      (by simpa using mul_le_mul (hw1 t xy.1) (hw1 t xy.2) (hw t xy.2) (show (0:ℝ)≤1 by norm_num))
  have sqInt (f : X×X→ℝ) (hm : Measurable f) (hb : ∀ x,‖f x‖≤1) :
      Integrable (fun xy=>f xy^2) (μ.prod μ) :=
    (integrable_const (1:ℝ)).mono' (hm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun xy=>by
        rw [Real.norm_eq_abs,abs_pow]
        have hh := pow_le_pow_left₀ (abs_nonneg (f xy))
            (by simpa only [Real.norm_eq_abs] using hb xy) 2
        simpa using hh))
  have hFI := sqInt F hFm hFb
  have hUI (t : τ) := sqInt (U t) (hUm t) (hUb t)
  have hpoint (xy : X×X) : F xy^2≤∑ t,p t*(U t xy)^2 := by
    have h := weighted_reverse_root_triangle p (fun t=>Real.sqrt (w t (d xy)))
      (fun t=>Real.sqrt (w t xy.1*w t xy.2)) hp
    simp only [Real.sq_sqrt (hw _ _),Real.sq_sqrt (mul_nonneg (hw _ _) (hw _ _))] at h
    have he : (∑ t,p t*(w t xy.1*w t xy.2))=pairMean p w xy.1 xy.2:=by
      unfold pairMean
      apply Finset.sum_congr rfl
      intro t _
      ring
    rw [he] at h
    exact h
  have hI : Integrable (fun xy=>∑ t,p t*(U t xy)^2) (μ.prod μ) :=
    integrable_finsetSum _ (fun t _=>(hUI t).const_mul _)
  calc
    _≤∫ xy,∑ t,p t*(U t xy)^2 ∂μ.prod μ:=integral_mono hFI hI hpoint
    _=∑ t,p t*(∫ xy,(U t xy)^2 ∂μ.prod μ):=by
        rw [integral_finsetSum _ (fun t _=>(hUI t).const_mul _)];simp only [integral_const_mul]
    _≤∑ t,p t*A^2:=Finset.sum_le_sum (fun t _=>mul_le_mul_of_nonneg_left (hprim t) (hp t))
    _=A^2:=by rw [←Finset.sum_mul,hp1,one_mul]

theorem full_primitive_root_HS (p : τ → ℝ) (w : τ → X → ℝ) (d : X × X → X) (A β M : ℝ)
    (hA : 0 ≤ A) (hβ : 0 ≤ β)
    (hp : ∀ t, 0 < p t) (hp1 : ∑ t, p t = 1) (hM : 0 < M)
    (hμ : μ.real Set.univ ≤ M)
    (hd : Measurable d) (hwm : ∀ t, Measurable (w t))
    (hw : ∀ t x, 0 ≤ w t x) (hw1 : ∀ t x, w t x ≤ 1)
    (hprim : ∀ t, (∫ xy : X × X, (Real.sqrt (w t (d xy)) -
      Real.sqrt (w t xy.1 * w t xy.2)) ^ 2 ∂μ.prod μ) ≤ A ^ 2)
    (hStrong : ∀ (h : X → ℂ), Measurable h → (∃ C : ℝ, ∀ x, ‖h x‖ ≤ C) →
      ∑ s, p s * ‖mlin μ h (fun x => (normalized p w s x : ℂ))‖ ^ 2 ≤ β ^ 2 / M *
          (∫ x, ‖h x‖ ^ 2 ∂μ)) :
    (∫ xy : X×X,(Real.sqrt (meanMask p w (d xy))-
      Real.sqrt (meanMask p w xy.1*meanMask p w xy.2))^2 ∂μ.prod μ)≤(A+β)^2 := by
  let F : X×X→ℝ:=fun xy=>Real.sqrt (meanMask p w (d xy))-Real.sqrt (pairMean p w xy.1 xy.2)
  let G : X×X→ℝ:=fun xy=>Real.sqrt (pairMean p w xy.1 xy.2)-Real.sqrt
      (meanMask p w xy.1*meanMask p w xy.2)
  let m:=meanMask p w
  have hmb (x : X):0≤m x ∧ m x≤1:=mean_bounds p w (fun t=>(hp t).le) hp1 hw hw1 x
  have hpb (x y : X):0≤pairMean p w x y ∧ pairMean p w x y≤1:=pair_bounds p w (fun t=>(hp t).le)
      hp1 hw hw1 x y
  have hm : Measurable m:=meanMask_measurable p w hwm
  have hpm := pairMean_measurable p w hwm
  have hFm : Measurable F:=(Real.continuous_sqrt.measurable.comp (hm.comp hd)).sub
      (Real.continuous_sqrt.measurable.comp hpm)
  have hGm : Measurable G:=(Real.continuous_sqrt.measurable.comp hpm).sub
    (Real.continuous_sqrt.measurable.comp ((hm.comp measurable_fst).mul (hm.comp measurable_snd)))
  have diffsqrt (a b : ℝ) (ha1 : a≤1) (hb1 : b≤1) : ‖Real.sqrt a-Real.sqrt b‖≤1 := by
    have ha' : Real.sqrt a≤1:=by simpa using Real.sqrt_le_sqrt ha1
    have hb' : Real.sqrt b≤1:=by simpa using Real.sqrt_le_sqrt hb1
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [Real.sqrt_nonneg a],by linarith [Real.sqrt_nonneg b]⟩
  have hFb (xy : X×X):‖F xy‖≤1:=diffsqrt _ _ (hmb _).2 (hpb _ _).2
  have hGb (xy : X×X):‖G xy‖≤1:=diffsqrt _ _ (hpb _ _).2
    (by simpa using mul_le_mul (hmb xy.1).2 (hmb xy.2).2 (hmb xy.2).1 (show (0:ℝ)≤1 by norm_num))
  have hF2 := primitive_root_HS μ p w d A (fun t=>(hp t).le) hp1 hd hwm hw hw1 hprim
  have hG2 := normalized_root_HS μ p w β M hp hp1 hM hμ hwm hw hw1 hStrong
  have h := bounded_square_triangle (μ.prod μ) F G A β 1 hA hβ hFm hGm hFb hGb hF2 hG2
  have he : (fun xy : X×X=>(Real.sqrt (m (d xy))-Real.sqrt (m xy.1*m xy.2))^2)=
      fun xy=>(F xy+G xy)^2:=by
    funext xy
    unfold F G m
    ring
  change (∫ xy : X×X,(Real.sqrt (m (d xy))-Real.sqrt (m xy.1*m xy.2))^2 ∂μ.prod μ)≤_
  rw [he]
  exact h

section ActualFourier
open FourierMeasureTransfer WeakVarianceCore FourierMeasureSelfCharge

theorem witness_square_root_energy {ι : Type*} [Fintype ι]
    (ν : Measure ℝ) [IsFiniteMeasure ν] (p : ι → ℝ) (s : ι → ℝ) (α : ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hweak : mweak ν p (fun t => χ (s t)) (α ^ 2)) :
    rootErrorEnergy ν (fun x=>‖witnessMean p s x‖^2)≤(2*α)^2 := by
  unfold rootErrorEnergy rootError
  simp only [←mul_pow,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  have h := ordinary_root_HS ν p s α hp hp1 hweak
  simp only [sq_abs] at h
  exact h.trans (by ring_nf; exact le_refl _)

theorem actual_primitive_square_mask {ι : Type*} [Fintype ι] (ν : Measure ℝ) [IsFiniteMeasure ν]
    (p : τ → ℝ) (q : τ → ι → ℝ) (s : τ → ι → ℝ) (α β M : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hp : ∀ t, 0 < p t) (hp1 : ∑ t, p t = 1) (hM : 0 < M) (hν : ν.real Set.univ ≤ M)
    (hq : ∀ t i, 0 ≤ q t i) (hq1 : ∀ t, ∑ i, q t i = 1)
    (hweak : ∀ t, mweak ν (q t) (fun i => χ (s t i)) (α ^ 2))
    (hStrong : ∀ (h : ℝ → ℂ), Measurable h → (∃ C : ℝ, ∀ x, ‖h x‖ ≤ C) →
      ∑ t, p t * ‖mlin ν h
          (fun x => (normalized p (fun t x => ‖witnessMean (q t) (s t) x‖ ^ 2) t x : ℂ))‖ ^ 2 ≤
        β ^ 2 / M * (∫ x, ‖h x‖ ^ 2 ∂ν)) :
    rootErrorEnergy ν (meanMask p (fun t x=>‖witnessMean (q t) (s t) x‖^2))≤(2*α+β)^2 := by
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
  have hpR (t : τ) := witness_square_root_energy ν (q t) (s t) α (hq t) (hq1 t) (hweak t)
  exact full_primitive_root_HS ν p w (fun xy : ℝ×ℝ =>xy.1-xy.2) (2*α) β M
    (by positivity) hβ hp hp1 hM hν (measurable_fst.sub measurable_snd) hwm hw hw1 hpR hStrong

theorem actual_root_self_charge (ν : Measure ℝ) [IsFiniteMeasure ν] (w : ℝ → ℝ) (M δ E : ℝ)
    (hν : ν.real Set.univ ≤ M) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hwm : Continuous w) (hw : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hErr : rootErrorEnergy ν w ≤ E ^ 2) :
    rootNovelty ν (fun xy => fullResidual (w xy.1) (w xy.2) (w (xy.1-xy.2)) δ)
      (fun x=>Real.sqrt (w x))≤M^2*Real.sqrt δ+2*M*E := by
  let a : ℝ×ℝ→ℝ:=fun xy=>w xy.1
  let b : ℝ×ℝ→ℝ:=fun xy=>w xy.2
  let c : ℝ×ℝ→ℝ:=fun xy=>w (xy.1-xy.2)
  let R : ℝ×ℝ→ℝ:=fun xy=>fullResidual (a xy) (b xy) (c xy) δ
  have hMass : (ν.prod ν).real Set.univ≤M^2:=pairMass_bound ν M hν
  have haM : Continuous a:=hwm.comp continuous_fst
  have hbM : Continuous b:=hwm.comp continuous_snd
  have hcM : Continuous c:=hwm.comp (continuous_fst.sub continuous_snd)
  have hRM : Continuous R:=fullResidual_continuous a b c δ hδ haM hbM hcM
  have ha (x : ℝ×ℝ) : 0≤a x:=hw _
  have hb (x : ℝ×ℝ) : 0≤b x:=hw _
  have hc (x : ℝ×ℝ) : 0≤c x:=hw _
  have ha1 (x : ℝ×ℝ) : a x≤1:=hw1 _
  have hb1 (x : ℝ×ℝ) : b x≤1:=hw1 _
  have hc1 (x : ℝ×ℝ) : c x≤1:=hw1 _
  have hL2 : (∫ xy : ℝ×ℝ,|Real.sqrt (a xy*b xy)-Real.sqrt (c xy)|^2 ∂ν.prod ν)≤E^2 := by
    simp_rw [abs_sub_comm (Real.sqrt (a _*b _)) _,sq_abs]
    exact hErr
  have h := integrated_root_charge (Y:=ℝ×ℝ) (ν.prod ν) a b c R δ M E hMass hM hE
    haM.measurable hbM.measurable hcM.measurable hRM.measurable ha ha1 hb hb1 hc hc1
    hδ hδ1 (fun _=>rfl) hL2
  change (∫ xy : ℝ×ℝ,R xy*Real.sqrt (a xy)*Real.sqrt (b xy) ∂ν.prod ν)≤_
  calc
    _=∫ xy,R xy*Real.sqrt (a xy*b xy) ∂ν.prod ν:=by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun xy=>by
        change R xy*Real.sqrt (a xy)*Real.sqrt (b xy)=R xy*Real.sqrt (a xy*b xy)
        rw [Real.sqrt_mul (ha xy)]
        ring)
    _≤_:=h

end ActualFourier
end FourierRootMixture

end
end FourierBank
