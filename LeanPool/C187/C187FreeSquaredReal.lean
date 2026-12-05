/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187ConfigKineticFactor
public import LeanPool.C187.C187WeakFourier

/-! The squared free Fourier operator preserves real states, by the real Green kernel. -/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace C187.PassB

variable {L : ℕ}

local notation "Z" => KatoConfiguration L
local notation "Y" => KatoEuclideanConfiguration L
local notation "RealConfig" => Lp ℝ 2 (volume : Measure Z)
local notation "ComplexConfig" => Lp ℂ 2 (volume : Measure Z)
local notation "ComplexEuclidean" => Lp ℂ 2 (volume : Measure Y)

private theorem real_inner_kernel_compare (a b c d : ℝ) :
    RCLike.re ⟪(a : ℂ) + Complex.I * (b : ℂ), (c : ℂ) + Complex.I * (d : ℂ)⟫_ℂ =
    RCLike.re ⟪(a : ℂ) - Complex.I * (b : ℂ), (c : ℂ) - Complex.I * (d : ℂ)⟫_ℂ := by
  simp only [RCLike.inner_apply, RCLike.re_eq_complex_re, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_mul_im]
  ring

private theorem ae_im_zero_eq_ofReal_re {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {u : E → ℂ} (h : ∀ᵐ x ∂μ, (u x).im = 0) :
    u =ᵐ[μ] fun x ↦ ((u x).re : ℂ) := by
  filter_upwards [h] with x hx
  apply Complex.ext
  · simp only [Complex.ofReal_re]
  · simpa only [Complex.ofReal_im] using hx

private theorem ae_imaginary_probe (h : RealConfig) :
    ((Complex.I • Complex.ofRealCLM.compLp h : ComplexConfig) : Z → ℂ) =ᵐ[volume]
      fun x ↦ Complex.I * (h x : ℂ) := by
  filter_upwards [Complex.ofRealCLM.coeFn_compLp h,
    Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLp h)] with x hx hs
  change (Complex.ofRealCLM.compLp h : ComplexConfig) x = (h x : ℂ) at hx
  change (Complex.I • Complex.ofRealCLM.compLp h : ComplexConfig) x =
    Complex.I * (Complex.ofRealCLM.compLp h : ComplexConfig) x at hs
  rw [hs, hx]

private theorem norm_sq_configKineticInvSqrt_add_I_eq_sub_I {rate : ℝ}
    (hrate : 0 < rate) (f : ComplexConfig) (hf : ∀ᵐ x ∂volume, (f x).im = 0)
    (h : RealConfig) :
    ‖configKineticInvSqrt L hrate (f + Complex.I • Complex.ofRealCLM.compLp h)‖ ^ 2 =
    ‖configKineticInvSqrt L hrate (f - Complex.I • Complex.ofRealCLM.compLp h)‖ ^ 2 := by
  let q : ComplexConfig := Complex.I • Complex.ofRealCLM.compLp h
  have hq : (q : Z → ℂ) =ᵐ[volume] fun x ↦ Complex.I * (h x : ℂ) := ae_imaginary_probe h
  have hf' := ae_im_zero_eq_ofReal_re hf
  have hplus : ((f + q : ComplexConfig) : Z → ℂ) =ᵐ[volume]
      fun x ↦ ((f x).re : ℂ) + Complex.I * (h x : ℂ) := by
    filter_upwards [Lp.coeFn_add f q, hf', hq] with x ha hb hc
    change (f + q) x = f x + q x at ha
    rw [ha, hb, hc, Complex.ofReal_re]
  have hminus : ((f - q : ComplexConfig) : Z → ℂ) =ᵐ[volume]
      fun x ↦ ((f x).re : ℂ) - Complex.I * (h x : ℂ) := by
    filter_upwards [Lp.coeFn_sub f q, hf', hq] with x ha hb hc
    change (f - q) x = f x - q x at ha
    rw [ha, hb, hc, Complex.ofReal_re]
  change ‖configKineticInvSqrt L hrate (f + q)‖ ^ 2 =
    ‖configKineticInvSqrt L hrate (f - q)‖ ^ 2
  rw [norm_sq_configKineticInvSqrt_eq_kernel hrate, norm_sq_configKineticInvSqrt_eq_kernel hrate]
  apply integral_congr_ae
  filter_upwards [
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Z)) (ν := volume)).ae hplus,
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Z)) (ν := volume)).ae hplus,
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Z)) (ν := volume)).ae hminus,
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Z)) (ν := volume)).ae hminus]
    with z hp1 hp2 hm1 hm2
  change (f + q) z.1 = ((f z.1).re : ℂ) + Complex.I * (h z.1 : ℂ) at hp1
  change (f + q) z.2 = ((f z.2).re : ℂ) + Complex.I * (h z.2 : ℂ) at hp2
  change (f - q) z.1 = ((f z.1).re : ℂ) - Complex.I * (h z.1 : ℂ) at hm1
  change (f - q) z.2 = ((f z.2).re : ℂ) - Complex.I * (h z.2 : ℂ) at hm2
  rw [hp1, hp2, hm1, hm2, real_inner_kernel_compare]

private theorem re_inner_imaginary_part_eq_sq (u : ComplexConfig) :
    let h : RealConfig := Complex.imCLM.compLp u
    RCLike.re ⟪u, (Complex.I • Complex.ofRealCLM.compLp h : ComplexConfig)⟫_ℂ = ‖h‖ ^ 2 := by
  let h : RealConfig := Complex.imCLM.compLp u
  let q : ComplexConfig := Complex.I • Complex.ofRealCLM.compLp h
  change RCLike.re ⟪u, q⟫_ℂ = ‖h‖ ^ 2
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_re (L2.integrable_inner u q),
    L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_imaginary_probe h, Complex.imCLM.coeFn_compLp u] with x hx him
  change h x = (u x).im at him
  rw [hx]
  simp only [RCLike.inner_apply, RCLike.re_eq_complex_re, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.I_mul_im, Complex.ofReal_im, Complex.ofReal_re,
    Complex.I_re, mul_zero, zero_mul, sub_zero, zero_sub, mul_neg, neg_neg,
    RCLike.conj_to_real, him]

/-- The squared configuration inverse factor maps the real subspace into itself. -/
theorem configSquaredKineticInvSqrt_preserves_real {rate : ℝ} (hrate : 0 < rate)
    (f : ComplexConfig) (hf : ∀ᵐ x ∂volume, (f x).im = 0) :
    let S := configKineticInvSqrt L hrate
    ∀ᵐ x ∂volume, (S (S f) x).im = 0 := by
  let S := configKineticInvSqrt L hrate
  let u := S (S f)
  let h : RealConfig := Complex.imCLM.compLp u
  let q : ComplexConfig := Complex.I • Complex.ofRealCLM.compLp h
  have hnorm := norm_sq_configKineticInvSqrt_add_I_eq_sub_I hrate f hf h
  change ‖S (f + q)‖ ^ 2 = ‖S (f - q)‖ ^ 2 at hnorm
  rw [map_add, map_sub, norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ)] at hnorm
  have hcross : RCLike.re ⟪S f, S q⟫_ℂ = 0 := by linarith only [hnorm]
  have hs : S.adjoint = S := configKineticInvSqrt_adjoint L hrate
  have hmove := S.adjoint_inner_left q (S f)
  rw [hs] at hmove
  have hzero : h = 0 := by
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    have heval : RCLike.re ⟪u, q⟫_ℂ = ‖h‖ ^ 2 := re_inner_imaginary_part_eq_sq u
    exact heval.symm.trans (by change RCLike.re ⟪S (S f), q⟫_ℂ = 0; rw [hmove, hcross])
  have hh : (h : Z → ℝ) =ᵐ[volume] 0 := by rw [hzero]; exact Lp.coeFn_zero ℝ 2 volume
  change ∀ᵐ x ∂volume, (u x).im = 0
  filter_upwards [Complex.imCLM.coeFn_compLp u, hh] with x hx hc
  change h x = (u x).im at hx
  exact hx.symm.trans hc

/-- The same reality property in the matching Euclidean coordinates. -/
theorem freeSquaredKineticInvSqrt_preserves_real {rate : ℝ} (hrate : 0 < rate)
    (f : ComplexEuclidean) (hf : ∀ᵐ x ∂volume, (f x).im = 0) :
    let S := freeKineticInvSqrt (E := Y) hrate
    ∀ᵐ x ∂volume, (S (S f) x).im = 0 := by
  let e := katoEuclideanEquiv L
  let U := configEuclideanL2 L
  let A := configKineticInvSqrt L hrate
  let S := freeKineticInvSqrt (E := Y) hrate
  have he : MeasurePreserving e := volume_preserving_katoEuclideanEquiv L
  have hIn : (U.symm f : Z → ℂ) =ᵐ[volume] fun x ↦ f (e x) := by
    filter_upwards [he.quasiMeasurePreserving.ae (coeFn_configEuclideanL2 (U.symm f))]
      with x hx
    change U (U.symm f) (e x) = U.symm f (e.symm (e x)) at hx
    rw [U.apply_symm_apply, e.symm_apply_apply] at hx
    exact hx.symm
  have hRealIn : ∀ᵐ x ∂volume, (U.symm f x).im = 0 := by
    filter_upwards [hIn, he.quasiMeasurePreserving.ae hf] with x hx hf'
    rw [hx]
    exact hf'
  have hRealA : ∀ᵐ x ∂volume, (A (A (U.symm f)) x).im = 0 :=
    configSquaredKineticInvSqrt_preserves_real hrate (U.symm f) hRealIn
  have hJoin (g : ComplexConfig) : U (A g) = S (U g) := by
    change U (U.symm (S (U g))) = S (U g)
    exact U.apply_symm_apply _
  have hOut : U (A (A (U.symm f))) = S (S f) := by rw [hJoin, hJoin, U.apply_symm_apply]
  change ∀ᵐ x ∂volume, (S (S f) x).im = 0
  filter_upwards [coeFn_configEuclideanL2 (A (A (U.symm f))),
    he.symm.quasiMeasurePreserving.ae hRealA] with x hx hreal
  change U (A (A (U.symm f))) x = A (A (U.symm f)) (e.symm x) at hx
  change (A (A (U.symm f)) (e.symm x)).im = 0 at hreal
  rw [← hOut, hx]
  exact hreal

/-- For real forcing, the exact complexification of the real-part resolvent
is the full squared Fourier multiplier used by the mixed weak form. -/
theorem freeSquaredKineticInvSqrt_complexify_re {rate : ℝ} (hrate : 0 < rate)
    {f : Y → ℝ} (hf : MemLp f 2 volume) :
    let S := freeKineticInvSqrt (E := Y) hrate
    let u := S (S (complexifyL2 hf))
    complexifyL2 (Lp.memLp u).re = u := by
  let S := freeKineticInvSqrt (E := Y) hrate
  let u := S (S (complexifyL2 hf))
  have hin : ∀ᵐ x ∂volume, (complexifyL2 hf x).im = 0 := by
    filter_upwards [ae_complexifyL2 hf] with x hx
    rw [hx, Complex.ofReal_im]
  have hu : ∀ᵐ x ∂volume, (u x).im = 0 :=
    freeSquaredKineticInvSqrt_preserves_real hrate (complexifyL2 hf) hin
  change complexifyL2 (Lp.memLp u).re = u
  apply Lp.ext
  exact (ae_complexifyL2 (Lp.memLp u).re).trans (ae_im_zero_eq_ofReal_re hu).symm

end C187.PassB
