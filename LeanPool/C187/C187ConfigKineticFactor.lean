/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187KatoEuclideanL2
public import LeanPool.C187.C187FreeKineticKernel
public import LeanPool.C187.C187FreeResolventFourier

/-! # Config kinetic factor -/

@[expose] public section

open MeasureTheory
open scoped ENNReal FourierTransform

namespace C187.PassB

/-- The shifted free kinetic inverse factor in labeled physical coordinates. -/
noncomputable def configKineticInvSqrt (L : ℕ) {rate : ℝ} (hrate : 0 < rate) :
    Lp (α := KatoConfiguration L) ℂ 2 →L[ℂ] Lp (α := KatoConfiguration L) ℂ 2 :=
  let U := configEuclideanL2 L
  (U.symm : _ →L[ℂ] _) ∘L (freeKineticInvSqrt (E := KatoEuclideanConfiguration L) hrate) ∘L
    (U : _ →L[ℂ] _)

theorem configKineticInvSqrt_adjoint (L : ℕ) {rate : ℝ} (hrate : 0 < rate) :
    (configKineticInvSqrt L hrate).adjoint = configKineticInvSqrt L hrate := by
  let X := Lp ℂ 2 (volume : Measure (KatoConfiguration L))
  let Y := Lp ℂ 2 (volume : Measure (KatoEuclideanConfiguration L))
  let U := configEuclideanL2 L
  let A : X →L[ℂ] Y := U
  let B : Y →L[ℂ] X := U.symm
  let S : Y →L[ℂ] Y := freeKineticInvSqrt (E := KatoEuclideanConfiguration L) hrate
  change (B ∘L S ∘L A).adjoint = B ∘L S ∘L A
  have hA : A.adjoint = B := U.adjoint_eq_symm
  have hS : IsSelfAdjoint S := ContinuousLinearMap.isSelfAdjoint_iff'.mpr
    (freeKineticInvSqrt_adjoint (E := KatoEuclideanConfiguration L) hrate)
  have hconj : IsSelfAdjoint (A.adjoint ∘L S ∘L A) := IsSelfAdjoint.adjoint_conj hS A
  exact (hA ▸ hconj).adjoint_eq

/-- The physical positive free resolvent and the spectral kinetic square
root give the same quadratic pairing on labeled L². -/
theorem norm_sq_configKineticInvSqrt_eq_kernel {L : ℕ} {rate : ℝ} (hrate : 0 < rate)
    (f : Lp (α := KatoConfiguration L) ℂ 2) :
    ‖configKineticInvSqrt L hrate f‖ ^ 2 =
      ∫ z, (configFreeResolventKernel rate z).toReal *
        RCLike.re (inner ℂ (f z.1) (f z.2))
        ∂(volume : Measure (KatoConfiguration L)).prod volume := by
  let e := katoEuclideanEquiv L
  let X := KatoConfiguration L
  let Y := KatoEuclideanConfiguration L
  let U := configEuclideanL2 L
  let r : Y → ℝ := fun y ↦ (configFreeResolventKernel rate (0, e.symm y)).toReal
  have hm' : Measurable (fun y : Y ↦ ((0 : X), e.symm y)) :=
    measurable_const.prodMk e.symm.measurable
  have hm : Measurable r :=
    ENNReal.measurable_toReal.comp ((measurable_configFreeResolventKernel L rate).comp hm')
  have hr : Integrable r := by
    have h := (integrable_centeredFreeResolventDensity (L := L) hrate).re
    simpa [centeredFreeResolventDensity, e, r] using h
  have hpos (y : Y) : 0 ≤ r y := ENNReal.toReal_nonneg
  have hsub (x y : Y) :
      r (y - x) = (configFreeResolventKernel rate (e.symm x, e.symm y)).toReal := by
    unfold r
    rw [katoEuclideanEquiv_symm_sub, configFreeResolventKernel_sub rate (e.symm x) (e.symm y)]
  have heven (y : Y) : r (-y) = r y := by
    have ho : e.symm 0 = (0 : X) := by
      simpa only [sub_self] using katoEuclideanEquiv_symm_sub (0 : Y) 0
    rw [← zero_sub y, hsub, ho, configFreeResolventKernel_symmetric]
  have hmult (ξ : Y) :
      𝓕 (fun x : Y ↦ (r x : ℂ)) ξ = ((freeKineticSymbol rate ξ : ℝ) : ℂ)⁻¹ :=
    fourier_configFreeResolventKernel_zero (L := L) hrate ξ
  change ‖U.symm (freeKineticInvSqrt hrate (U f))‖ ^ 2 = _
  rw [U.symm.norm_map, norm_sq_freeKineticInvSqrt_eq_centeredKernel hrate hm hr hpos heven hmult]
  let g (z : Y × Y) := r (z.2 - z.1) * RCLike.re (inner ℂ ((U f) z.1) ((U f) z.2))
  have he := volume_preserving_katoEuclideanEquiv L
  have hπ : MeasurePreserving (e.prodCongr e)
      ((volume : Measure X).prod volume) ((volume : Measure Y).prod volume) := he.prod he
  change (∫ z, g z ∂(volume : Measure Y).prod volume) = _
  rw [← hπ.integral_comp' g]
  apply integral_congr_ae
  have hf : (fun x : X ↦ U f (e x)) =ᵐ[(volume : Measure X)] f := by
    filter_upwards [he.quasiMeasurePreserving.ae (coeFn_configEuclideanL2 f)] with x hx
    change U f (e x) = f (e.symm (e x)) at hx
    simpa only [e.symm_apply_apply] using hx
  filter_upwards [
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure X)) (ν := volume)).ae hf,
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure X)) (ν := volume)).ae hf]
    with z h₁ h₂
  change r (e z.2 - e z.1) * RCLike.re (inner ℂ ((U f) (e z.1)) ((U f) (e z.2))) =
    (configFreeResolventKernel rate z).toReal * RCLike.re (inner ℂ (f z.1) (f z.2))
  rw [h₁, h₂, hsub, e.symm_apply_apply, e.symm_apply_apply]

theorem exists_configKineticInvSqrt_preimage {L : ℕ} {rate : ℝ} (hrate : 0 < rate)
    (u : Lp (α := KatoConfiguration L) ℂ 2)
    (hu : MemLp (freeKineticSqrtFrequency rate (configEuclideanL2 L u)) 2
      (volume : Measure (KatoEuclideanConfiguration L))) :
    ∃ v : Lp (α := KatoConfiguration L) ℂ 2, configKineticInvSqrt L hrate v = u ∧
      ENNReal.ofReal (‖v‖ ^ 2) = freeKineticShiftedEnergy rate (configEuclideanL2 L u) := by
  let U := configEuclideanL2 L
  obtain ⟨v, hv, henergy⟩ := exists_freeKineticInvSqrt_preimage hrate (U u) hu
  refine ⟨U.symm v, ?_, ?_⟩
  · change U.symm (freeKineticInvSqrt hrate (U (U.symm v))) = u
    rw [U.apply_symm_apply, hv, U.symm_apply_apply]
  · rw [U.symm.norm_map]
    exact henergy

end C187.PassB
