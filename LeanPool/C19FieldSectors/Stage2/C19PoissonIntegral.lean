/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # C19Poisson Integral -/

@[expose] public section

namespace LeanEinstein

noncomputable section
open MeasureTheory Set Filter Topology

/-- Euclidean norm of a pair of transverse frequencies. -/
def transverseRadius (p : ℝ × ℝ) : ℝ := Real.sqrt (p.1^2+p.2^2)

/-- Transverse Fourier profile exp(−r)/(2r) used in the continuum inversion. -/
def poissonSlice (p : ℝ × ℝ) : ℝ :=
  Real.exp (-transverseRadius p)/(2*transverseRadius p)

private theorem c19_exp_cos_integral (v : ℝ) :
    (∫ r : ℝ in Ioi 0, Real.exp (-r)*Real.cos (v*r)) =
      (1+v^2)⁻¹ := by
  let a : ℂ := -1+ (v : ℂ)*Complex.I
  have ha : a.re < 0 := by simp [a]
  have h : (∫ r : ℝ in Ioi 0, Complex.exp (a*r)).re =
      (-1/a).re := by
    rw [integral_exp_mul_complex_Ioi ha]
    simp
  have hRe := integral_re (integrableOn_exp_mul_complex_Ioi ha 0)
  simp only [RCLike.re_to_complex] at hRe
  rw [← hRe] at h
  have he (r : ℝ) : (Complex.exp (a*r)).re = Real.exp (-r)*Real.cos (v*r) := by
    rw [Complex.exp_re]
    simp [a,Complex.mul_re,Complex.mul_im]
  simp_rw [he] at h
  have hVal : (-1/a).re = (1+v^2)⁻¹ := by
    simp [Complex.div_re,Complex.normSq_apply,a,pow_two,one_div]
  exact h.trans hVal

private theorem c19_angular_rational (a b : ℝ) :
    (∫ t : ℝ, (1+t^2+(a+b*t)^2)⁻¹) =
      Real.pi / Real.sqrt (1+a^2+b^2) := by
  let k := 1+b^2
  let s := Real.sqrt (1+a^2+b^2)
  let v (t : ℝ) := (k*t+a*b)/s
  let f (x : ℝ) := (1+x^2)⁻¹
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hk : 0 < k := by unfold k; positivity
  have hs₂ : s^2 = 1+a^2+b^2 := Real.sq_sqrt (by positivity)
  have hEval (t : ℝ) : (1+t^2+(a+b*t)^2)⁻¹ = (k/s^2)*f (v t) := by
    unfold f
    have he : 1+(v t)^2 = k/s^2*(1+t^2+(a+b*t)^2) := by
      unfold v
      field_simp [hs.ne']
      dsimp [k]
      rw [hs₂]
      ring
    rw [he]
    field_simp [hs.ne',hk.ne',show (1:ℝ)+t^2+(a+b*t)^2 ≠ 0 by positivity]
  have hv (t : ℝ) : HasDerivAt v (k/s) t := by
    simpa only [v,id_eq,mul_one] using
      (((hasDerivAt_id t).const_mul k).add_const (a*b)).div_const s
  have hvInj : Function.Injective v := by
    intro x y h
    have hh := (div_left_inj₀ hs.ne').1 h
    change k*x+a*b = k*y+a*b at hh
    exact mul_left_cancel₀ hk.ne' (add_right_cancel hh)
  have hvSurj : Function.Surjective v := by
    intro y
    refine ⟨(s*y-a*b)/k, ?_⟩
    unfold v
    field_simp [hk.ne',hs.ne']
    ring
  have hChange := integral_image_eq_integral_abs_deriv_smul (f := v)
    (f' := fun _ => k/s) MeasurableSet.univ (fun t _ => (hv t).hasDerivWithinAt) hvInj.injOn f
  rw [image_univ,hvSurj.range_eq,setIntegral_univ,setIntegral_univ] at hChange
  simp only [abs_of_pos (div_pos hk hs),smul_eq_mul,integral_const_mul] at hChange
  have hPi : (∫ x, f x) = Real.pi := integral_univ_inv_one_add_sq
  rw [hPi] at hChange
  simp_rw [hEval,integral_const_mul]
  have hh : (∫ t, f (v t)) = Real.pi/(k/s) :=
    (eq_div_iff (div_pos hk hs).ne').2 (by linarith only [hChange])
  rw [hh]
  change k/s^2*(Real.pi/(k/s)) = Real.pi/s
  field_simp [hk.ne',hs.ne']

/-- The angular integral after integrating out the positive radius. -/
theorem c19_poisson_angular_integral (a b : ℝ) :
    (∫ θ : ℝ in Ioo (-Real.pi) Real.pi,
      (1+(a*Real.cos θ+b*Real.sin θ)^2)⁻¹) =
      2*Real.pi / Real.sqrt (1+a^2+b^2) := by
  let f (θ : ℝ) := (1+(a*Real.cos θ+b*Real.sin θ)^2)⁻¹
  have hPer : Function.Periodic f Real.pi := by
    intro θ
    dsimp [f]
    rw [Real.cos_add_pi,Real.sin_add_pi]
    congr 1
    ring
  have hCont : Continuous f := by
    unfold f
    apply Continuous.inv₀ (by fun_prop)
    intro θ
    positivity
  have hArc := integral_image_eq_integral_abs_deriv_smul (f := Real.arctan)
    (f' := fun t => (1+t^2)⁻¹) MeasurableSet.univ
    (fun t _ => (Real.hasDerivAt_arctan' t).hasDerivWithinAt) Real.arctan_injective.injOn f
  rw [image_univ,Real.range_arctan,setIntegral_univ] at hArc
  have hForm (t : ℝ) : |(1+t^2)⁻¹| • f (Real.arctan t) =
      (1+t^2+(a+b*t)^2)⁻¹ := by
    have hs : 0 < √(1+t^2) := Real.sqrt_pos.2 (by positivity)
    have ht : (√(1+t^2))^2 = 1+t^2 := Real.sq_sqrt (by positivity)
    have h1 : 0 < 1+t^2 := by positivity
    rw [abs_of_nonneg (by positivity),smul_eq_mul]
    unfold f
    rw [Real.cos_arctan,Real.sin_arctan]
    have he : a*(1/√(1+t^2))+b*(t/√(1+t^2)) = (a+b*t)/√(1+t^2) := by ring
    rw [he,div_pow,ht]
    field_simp [h1.ne',show (1:ℝ)+t^2+(a+b*t)^2 ≠ 0 by positivity]
  simp_rw [hForm,c19_angular_rational] at hArc
  have hChange (l r : ℝ) (h : l ≤ r) :
      (∫ θ in l..r, f θ) = ∫ θ in Ioo l r, f θ := by
    rw [intervalIntegral.integral_of_le h,setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  have hPerInt := hPer.intervalIntegral_add_zsmul_eq 2 (-Real.pi)
    (fun l r => hCont.intervalIntegrable l r)
  rw [show -Real.pi+(2:ℤ) • Real.pi = Real.pi by simp; ring,
    hChange _ _ (by linarith [Real.pi_pos])] at hPerInt
  have hShift := hPer.intervalIntegral_add_eq (-Real.pi) (-(Real.pi/2))
  rw [neg_add_cancel,show -(Real.pi/2)+Real.pi = Real.pi/2 by ring] at hShift
  rw [hChange (-(Real.pi/2)) (Real.pi/2) (by linarith [Real.pi_pos])] at hShift
  rw [neg_add_cancel,hShift,hArc] at hPerInt
  convert hPerInt using 1
  norm_num [zsmul_eq_mul]
  ring

private theorem c19_polar_radius (p : ℝ × ℝ) (hp : p ∈ polarCoord.target) :
    transverseRadius (polarCoord.symm p) = p.1 := by
  have h : 0 < p.1 := hp.1
  change √((p.1*Real.cos p.2)^2+(p.1*Real.sin p.2)^2) = p.1
  rw [show (p.1*Real.cos p.2)^2+(p.1*Real.sin p.2)^2 =
    p.1^2*(Real.sin p.2^2+Real.cos p.2^2) by ring,
    Real.sin_sq_add_cos_sq,mul_one,Real.sqrt_sq h.le]

theorem integrable_radial_exp_div_radius (a : ℝ) (ha : 0 < a) :
    Integrable (fun p : ℝ × ℝ => Real.exp (-a*transverseRadius p)/transverseRadius p) := by
  let f (p : ℝ × ℝ) := Real.exp (-a*transverseRadius p)/transverseRadius p
  have hMeas : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  change Integrable f
  rw [← integrableOn_univ,
    integrableOn_congr_set_ae polarCoord_source_ae_eq_univ.symm,
    ← polarCoord.symm_image_target_eq_source,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hMeas
      (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
      polarCoord.symm.injOn]
  have hE : IntegrableOn (fun x : ℝ => Real.exp (-a*x)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) _
  have hOne : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioo (-Real.pi) Real.pi) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hProd : IntegrableOn (fun p : ℝ × ℝ => Real.exp (-a*p.1) * 1) polarCoord.target := by
    rw [polarCoord_target,IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict]
    exact hE.mul_prod hOne
  refine hProd.congr_fun (fun p hp => ?_) hMeas
  have h0 : 0 < p.1 := hp.1
  rw [det_fderivPolarCoordSymm,abs_of_pos h0,smul_eq_mul]
  dsimp only [f]
  rw [c19_polar_radius p hp,mul_one,mul_div_cancel₀ _ h0.ne']

private theorem c19_poisson_cos_sum (a b : ℝ) :
    (∫ p, poissonSlice p*Real.cos (a*p.1+b*p.2)) =
      Real.pi / Real.sqrt (1+a^2+b^2) := by
  let f (p : ℝ × ℝ) := Real.exp (-p.1)*Real.cos ((a*Real.cos p.2+b*Real.sin p.2)*p.1)
  have hMeas : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  have hInt : IntegrableOn f polarCoord.target := by
    have he : IntegrableOn (fun r : ℝ => Real.exp (-r)) (Ioi 0) := by
      simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
    have hOne : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioo (-Real.pi) Real.pi) :=
      integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have hProd : Integrable (fun p : ℝ × ℝ => Real.exp (-p.1) * 1)
        (volume.restrict polarCoord.target) := by
      rw [polarCoord_target,Measure.volume_eq_prod,← Measure.prod_restrict]
      exact he.mul_prod hOne
    have hf : Continuous f := by unfold f; fun_prop
    exact hProd.mono' hf.aestronglyMeasurable (Eventually.of_forall fun p => by
      unfold f
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),mul_one]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _))
  calc
    _ = ∫ p in polarCoord.target, (1/2 : ℝ)*f p := by
      rw [← integral_comp_polarCoord_symm]
      apply setIntegral_congr_fun hMeas
      intro p hp
      dsimp only [poissonSlice, f]
      rw [c19_polar_radius p hp,smul_eq_mul]
      have h0 : 0 < p.1 := hp.1
      change p.1*(Real.exp (-p.1)/(2*p.1)*
        Real.cos (a*(p.1*Real.cos p.2)+b*(p.1*Real.sin p.2))) = _
      rw [show a*(p.1*Real.cos p.2)+b*(p.1*Real.sin p.2) =
        (a*Real.cos p.2+b*Real.sin p.2)*p.1 by ring]
      field_simp [h0.ne']
    _ = (1/2 : ℝ)*(∫ θ : ℝ in Ioo (-Real.pi) Real.pi,
        (1+(a*Real.cos θ+b*Real.sin θ)^2)⁻¹) := by
      rw [integral_const_mul,polarCoord_target,Measure.volume_eq_prod,← Measure.prod_restrict]
      have hh : Integrable f
          ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
        rw [Measure.prod_restrict]
        simpa [IntegrableOn,polarCoord_target,Measure.volume_eq_prod] using hInt
      rw [integral_prod_symm _ hh]
      simp_rw [f,c19_exp_cos_integral]
    _ = _ := by rw [c19_poisson_angular_integral]; ring

theorem c19_poisson_cosine_transform (a b : ℝ) :
    (∫ p : ℝ × ℝ, Real.cos (a*p.1)*Real.cos (b*p.2)*poissonSlice p) =
      Real.pi / Real.sqrt (1+a^2+b^2) := by
  have hBase : Integrable poissonSlice := by
    have h := (integrable_radial_exp_div_radius 1 (by norm_num)).const_mul (1/2:ℝ)
    refine h.congr (Eventually.of_forall fun p => ?_)
    unfold poissonSlice
    simp only [neg_one_mul]
    ring
  have hEach (c : ℝ) :
      Integrable (fun p : ℝ × ℝ => poissonSlice p*Real.cos (a*p.1+c*p.2)) := by
    refine hBase.mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact (hBase.aestronglyMeasurable.mul
        (show Continuous (fun p : ℝ × ℝ => Real.cos (a*p.1+c*p.2)) by
          fun_prop).aestronglyMeasurable)
    · have hp : 0 ≤ poissonSlice p := by unfold poissonSlice transverseRadius; positivity
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp]
      exact mul_le_of_le_one_right hp (Real.abs_cos_le_one _)
  have hEq (p : ℝ × ℝ) :
      Real.cos (a*p.1)*Real.cos (b*p.2)*poissonSlice p =
        (1/2 : ℝ)*(poissonSlice p*Real.cos (a*p.1+b*p.2) +
          poissonSlice p*Real.cos (a*p.1+(-b)*p.2)) := by
    rw [neg_mul,← sub_eq_add_neg,Real.cos_add,Real.cos_sub]
    ring
  simp_rw [hEq,integral_const_mul]
  rw [integral_add (hEach b) (hEach (-b)),c19_poisson_cos_sum,c19_poisson_cos_sum]
  rw [neg_sq]
  ring

end
end LeanEinstein
