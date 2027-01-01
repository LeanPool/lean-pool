/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierTerminalCover
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! # Polar decomposition of complex measures -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierComplexPolar
open MeasureTheory VectorMeasure
open scoped MeasureTheory

variable {X : Type*} [MeasurableSpace X]

theorem complex_rnDeriv_measurable (z : ComplexMeasure X) (ν : Measure X) :
    Measurable (z.rnDeriv ν) := by
  have he : z.rnDeriv ν=fun x=>((z.re.rnDeriv ν x:ℝ):ℂ)+((z.im.rnDeriv ν x:ℝ):ℂ)*Complex.I:=by
    funext x
    apply Complex.ext <;> simp [ComplexMeasure.rnDeriv]
  rw [he]
  exact (Complex.continuous_ofReal.measurable.comp (SignedMeasure.measurable_rnDeriv _ _)).add
    ((Complex.continuous_ofReal.measurable.comp (SignedMeasure.measurable_rnDeriv _ _)).mul_const _)

theorem complex_variation_density (z : ComplexMeasure X) [IsFiniteMeasure z.variation] :
    z.variation.withDensityᵥ (z.rnDeriv z.variation)=z := by
  let ν:=z.variation
  have hz : z≪ᵥν.toENNRealVectorMeasure:=z.absolutelyContinuous
  have hr : z.re≪ᵥν.toENNRealVectorMeasure := by
    intro E hE
    change (z E).re=0
    rw [hz hE]
    simp
  have hi : z.im≪ᵥν.toENNRealVectorMeasure := by
    intro E hE
    change (z E).im=0
    rw [hz hE]
    simp
  have hrD := SignedMeasure.withDensityᵥ_rnDeriv_eq z.re ν hr
  have hiD := SignedMeasure.withDensityᵥ_rnDeriv_eq z.im ν hi
  have hI := ComplexMeasure.integrable_rnDeriv z ν
  ext E hE : 1
  rw [withDensityᵥ_apply hI hE]
  apply Complex.ext
  · rw [←RCLike.re_eq_complex_re,←integral_re hI.integrableOn,RCLike.re_eq_complex_re]
    have hh := congrArg (fun s : SignedMeasure X=>s E) hrD
    rw [withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) hE] at hh
    exact hh
  · rw [←RCLike.im_eq_complex_im,←integral_im hI.integrableOn,RCLike.im_eq_complex_im]
    have hh := congrArg (fun s : SignedMeasure X=>s E) hiD
    rw [withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) hE] at hh
    exact hh

theorem complex_variation_rn_norm_ae (z : ComplexMeasure X) [IsFiniteMeasure z.variation] :
    ∀ᵐ x∂z.variation,‖z.rnDeriv z.variation x‖=1 := by
  let ν:=z.variation
  let f:=z.rnDeriv ν
  have hD : ν.withDensityᵥ f=z:=complex_variation_density z
  have hEq : ν.withDensity (fun x=>‖f x‖ₑ)=ν:=by
    have h:=Measure.variation_withDensityᵥ (ComplexMeasure.integrable_rnDeriv z ν)
    rw [show ν.withDensityᵥ (z.rnDeriv ν)=z from hD] at h
    exact h.symm
  have hEq' : ν.withDensity (fun x=>‖f x‖ₑ)=ν.withDensity (fun _=>1):=by
    rw [hEq]
    exact (withDensity_one (μ:=ν)).symm
  have hAE : (fun x=>‖f x‖ₑ)=ᵐ[ν] (fun _=>1) :=
    (withDensity_eq_iff_of_sigmaFinite ((complex_rnDeriv_measurable z ν).eNorm.aemeasurable)
      measurable_const.aemeasurable).mp hEq'
  filter_upwards [hAE] with x hx
  have hh := congrArg ENNReal.toReal hx
  simpa using hh

/-- The Radon-Nikodym density of `z` with respect to its variation where it has norm one, and `1`
elsewhere. -/
def complexPolar (z : ComplexMeasure X) (x : X) : ℂ :=
  if ‖z.rnDeriv z.variation x‖=1 then z.rnDeriv z.variation x else 1

theorem complexPolar_measurable (z : ComplexMeasure X) : Measurable (complexPolar z) := by
  unfold complexPolar
  exact Measurable.ite
      (measurableSet_eq_fun (complex_rnDeriv_measurable z z.variation).norm measurable_const)
    (complex_rnDeriv_measurable z z.variation) measurable_const

theorem complexPolar_norm (z : ComplexMeasure X) (x : X) : ‖complexPolar z x‖=1 := by
  unfold complexPolar
  split_ifs with h
  · exact h
  · simp

theorem complexPolar_ae_eq (z : ComplexMeasure X) [IsFiniteMeasure z.variation] :
    complexPolar z=ᵐ[z.variation] z.rnDeriv z.variation := by
  filter_upwards [complex_variation_rn_norm_ae z] with x hx
  simp [complexPolar,hx]

theorem complexPolar_exact (z : ComplexMeasure X) [IsFiniteMeasure z.variation] :
    z.variation.withDensityᵥ (complexPolar z)=z :=
  (WithDensityᵥEq.congr_ae (complexPolar_ae_eq z)).trans (complex_variation_density z)

theorem complexPolar_integrable_mul (z : ComplexMeasure X) {f : X → ℂ}
    (hf : Integrable f z.variation) : Integrable (fun x=>f x*complexPolar z x) z.variation := by
  apply hf.norm.mono' (hf.aestronglyMeasurable.mul (complexPolar_measurable z).aestronglyMeasurable)
  filter_upwards [] with x
  simp [complexPolar_norm]

theorem complexPolar_integral (z : ComplexMeasure X) [IsFiniteMeasure z.variation]
    {f : X → ℂ} (hf : Integrable f z.variation) :
    VectorMeasure.integral z f (ContinuousLinearMap.mul ℝ ℂ)=
      ∫ x,f x*complexPolar z x ∂z.variation := by
  let B:=ContinuousLinearMap.mul ℝ ℂ
  let ν:=z.variation
  let P : (X→ℂ)→Prop:=fun f=>VectorMeasure.integral z f B=∫ x,f x*complexPolar z x ∂ν
  have hLip : LipschitzWith 1 (fun f : X→₁[ν]ℂ=>∫ x,f x*complexPolar z x ∂ν) := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [dist_eq_norm,←MeasureTheory.integral_sub
        (complexPolar_integrable_mul z (L1.integrable_coeFn f))
      (complexPolar_integrable_mul z (L1.integrable_coeFn g))]
    have he : (fun x=>f x*complexPolar z x-g x*complexPolar z x)=ᵐ[ν]
        (fun x=>(f-g) x*complexPolar z x):=by
      filter_upwards [Lp.coeFn_sub f g] with x hx
      rw [show (↑(f-g):X→ℂ) x=f x-g x from hx]
      ring
    rw [MeasureTheory.integral_congr_ae he]
    calc
      _ ≤ ∫ x,‖(f-g) x*complexPolar z x‖ ∂ν:=norm_integral_le_integral_norm _
      _ = _ := by
        simp only [norm_mul,complexPolar_norm,mul_one,NNReal.coe_one,one_mul,dist_eq_norm]
        exact (L1.norm_eq_integral_norm (f-g)).symm
  apply Integrable.induction P _ _ _ _ hf
  · intro c E hE hνE
    have hθ : Integrable (complexPolar z) ν:=by
      apply (integrable_const (1:ℝ)).mono' (complexPolar_measurable z).aestronglyMeasurable
      filter_upwards [] with x
      simp [complexPolar_norm]
    have hz := congrArg (fun w : ComplexMeasure X=>w E) (complexPolar_exact z)
    rw [withDensityᵥ_apply hθ hE] at hz
    change VectorMeasure.integral z (E.indicator fun _=>c) B=_
    rw [VectorMeasure.integral_eq_setToFun,setToFun_indicator_const _ hE hνE.ne,
      MeasureTheory.transpose_eq_cbmApplyMeasure,MeasureTheory.cbmApplyMeasure_apply]
    have he : (fun x=>(E.indicator fun _=>c) x*complexPolar z x)=
        E.indicator (fun x=>c*complexPolar z x):=by
      funext x
      by_cases hx:x∈E <;> simp [hx]
    rw [he,MeasureTheory.integral_indicator hE,integral_const_mul,hz]
    rfl
  · intro f g hd hf hg hpf hpg
    change VectorMeasure.integral z (f+g) B=_
    rw [VectorMeasure.integral_add hf hg,hpf,hpg,←MeasureTheory.integral_add
      (complexPolar_integrable_mul z hf) (complexPolar_integrable_mul z hg)]
    congr 1
    funext x
    simp [add_mul]
  · exact isClosed_eq VectorMeasure.continuous_integral hLip.continuous
  · intro f g he hf hP
    unfold P at *
    rw [←VectorMeasure.integral_congr_ae he,hP]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]

/-- The Fourier transform at `t` of the complex measure `z` with weight `w`. -/
def complexMaskedFourier (z : ComplexMeasure ℝ) (w : ℝ → ℂ) (t : ℝ) : ℂ :=
  VectorMeasure.integral z (fun x=>FourierMeasureTransfer.χ t x*w x)
    (ContinuousLinearMap.mul ℝ ℂ)

theorem native_masked_fourier (z : ComplexMeasure ℝ) [IsFiniteMeasure z.variation]
    (w : ℝ → ℂ) (t : ℝ) (hw : Measurable w) (D : ℝ) (hD : ∀ x, ‖w x‖ ≤ D) :
    complexMaskedFourier z w t=
      FourierMeasureTransfer.maskedFourier z.variation (complexPolar z) w t := by
  have hI : Integrable (fun x=>FourierMeasureTransfer.χ t x*w x) z.variation := by
    apply (integrable_const D).mono'
        ((FourierMeasureTransfer.χ_measurable t).mul hw).aestronglyMeasurable
    filter_upwards [] with x
    simpa [FourierMeasureTransfer.χ_norm] using hD x
  unfold complexMaskedFourier FourierMeasureTransfer.maskedFourier
  rw [complexPolar_integral z hI]
  congr 1
  funext x
  ring

theorem native_fourier_unitary_iff (z : ComplexMeasure ℝ) [IsFiniteMeasure z.variation] :
    (∀ t,‖complexMaskedFourier z (fun _=>1) t‖=1) ↔
      (∀ t,‖FourierMeasureTransfer.maskedFourier z.variation (complexPolar z) (fun _=>1) t‖=1) := by
  have h (t : ℝ):=native_masked_fourier z (fun _=>1) t measurable_const 1
    (by intro x; simp)
  simp_rw [h]


end FourierComplexPolar

end
end FourierBank
