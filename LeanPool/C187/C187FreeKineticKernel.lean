/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187FreeKineticFactor
public import LeanPool.C187.C187FreeResolventTestPairing
public import LeanPool.C187.C187KernelPairingContinuity

/-! # Free kinetic kernel -/

@[expose] public section

open MeasureTheory FourierTransform
open scoped ENNReal SchwartzMap FourierTransform Convolution

namespace C187

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "KineticL2" => Lp ℂ 2 (volume : Measure E)

private theorem integral_inner_convolution_eq_double {r : E → ℝ}
    (hr : Integrable r) (f : 𝓢(E, ℂ)) :
    (∫ x, inner ℂ (( (fun y : E ↦ (r y : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (f : E → ℂ)) x)
      (f x)) =
    ∫ z, r (z.2 - z.1) • inner ℂ (f z.1) (f z.2) ∂(volume : Measure E).prod volume := by
  let R : E → ℂ := fun x ↦ r x
  let g : E × E → ℂ := fun z ↦ R (z.2 - z.1) * f z.1
  have hR : Integrable R := hr.ofReal
  have hg : Integrable g ((volume : Measure E).prod volume) :=
    ((f.integrable (μ := volume)).convolution_integrand
      (ContinuousLinearMap.mul ℂ ℂ).flip hR).swap
  have hgi : Integrable (fun z : E × E ↦ inner ℂ (g z) (f z.2))
      ((volume : Measure E).prod volume) := by
    refine (hg.norm.const_mul (SchwartzMap.seminorm ℂ 0 0 f)).mono' ?_ ?_
    · exact hg.aestronglyMeasurable.inner
        (f.continuous.measurable.comp measurable_snd).aestronglyMeasurable
    · exact ae_of_all _ fun z ↦ (norm_inner_le_norm _ _).trans (by
        rw [mul_comm (SchwartzMap.seminorm ℂ 0 0 f)]
        exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ f z.2) (norm_nonneg _))
  have hpoint (z : E × E) :
      r (z.2 - z.1) • inner ℂ (f z.1) (f z.2) = inner ℂ (g z) (f z.2) := by
    change (R (z.2 - z.1)) * inner ℂ (f z.1) (f z.2) =
      inner ℂ (R (z.2 - z.1) * f z.1) (f z.2)
    rw [← smul_eq_mul (R (z.2 - z.1)) (f z.1), inner_smul_left]
    simp [R]
  simp_rw [hpoint]
  have hflip : (f : E → ℂ) ⋆[(ContinuousLinearMap.mul ℂ ℂ).flip] R =
      R ⋆[ContinuousLinearMap.mul ℂ ℂ] (f : E → ℂ) :=
    convolution_flip (ContinuousLinearMap.mul ℂ ℂ)
  change (∫ x, inner ℂ ((R ⋆[ContinuousLinearMap.mul ℂ ℂ] (f : E → ℂ)) x) (f x)) = _
  rw [integral_prod_symm _ hgi, ← hflip]
  apply integral_congr_ae
  filter_upwards [hg.prod_left_ae] with x hx
  change inner ℂ (∫ y, g (y, x)) (f x) = ∫ y, inner ℂ (g (y, x)) (f x)
  exact (((innerSL ℂ).flip (f x)).integral_comp_commSL RCLike.conj_smul hx).symm

/-- If a nonnegative integrable centered kernel has the free resolvent
symbol, then its quadratic pairing is the squared norm of the free
inverse kinetic square root on the full complex L² space. -/
theorem norm_sq_freeKineticInvSqrt_eq_centeredKernel {rate : ℝ} (hrate : 0 < rate)
    {r : E → ℝ} (hm : Measurable r) (hr : Integrable r) (hpos : ∀ x, 0 ≤ r x)
    (heven : ∀ x, r (-x) = r x)
    (hmult : ∀ ξ : E, 𝓕 (fun x : E ↦ (r x : ℂ)) ξ = ((freeKineticSymbol rate ξ : ℝ) : ℂ)⁻¹)
    (f : Lp (α := E) ℂ 2) :
    ‖freeKineticInvSqrt hrate f‖ ^ 2 =
      ∫ z, r (z.2 - z.1) * RCLike.re (inner ℂ (f z.1) (f z.2)) ∂(volume : Measure E).prod
          volume := by
  let R : E → ℂ := fun x ↦ r x
  let K : E × E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (r (z.2 - z.1))
  have hK : Measurable K :=
    ENNReal.measurable_ofReal.comp (hm.comp (measurable_snd.sub measurable_fst))
  have hsymm (x y : E) : K (x,y) = K (y,x) := by
    change ENNReal.ofReal (r (y - x)) = ENNReal.ofReal (r (x - y))
    rw [← heven (y - x), neg_sub]
  have hrow (x : E) : (∫⁻ y, K (x,y)) = ENNReal.ofReal (∫ y, r y) := by
    change (∫⁻ y, ENNReal.ofReal (r (y - x))) = _
    exact (lintegral_sub_right_eq_self (fun y : E ↦ ENNReal.ofReal (r y)) x).trans
      (ofReal_integral_eq_lintegral_ofReal hr (ae_of_all _ hpos)).symm
  have hcert := continuous_integrable_symmetric_kernel_quadratic (μ := (volume : Measure E))
    hK (fun _ ↦ ENNReal.ofReal_ne_top) hsymm ENNReal.ofReal_ne_top hrow
  have hkr (z : E × E) : (K z).toReal = r (z.2 - z.1) := ENNReal.toReal_ofReal (hpos _)
  simp_rw [hkr] at hcert
  let P (a : Lp (α := E) ℂ 2) : Prop :=
    ‖freeKineticInvSqrt hrate a‖ ^ 2 =
      RCLike.re (∫ z, r (z.2 - z.1) • inner ℂ (a z.1) (a z.2) ∂(volume : Measure E).prod volume)
  suffices hmain : P f by
    unfold P at hmain
    rw [hmain, ← integral_re (hcert.2 f)]
    apply integral_congr_ae
    exact ae_of_all _ fun z ↦ by
      change ((r (z.2 - z.1) : ℂ) * inner ℂ (f z.1) (f z.2)).re = _
      simp
  apply DenseRange.induction_on (p := P)
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2)
      (μ := (volume : Measure E)) ENNReal.ofNat_ne_top) f
  · apply isClosed_eq ((freeKineticInvSqrt hrate).continuous.norm.pow 2)
    exact Complex.continuous_re.comp hcert.1
  · intro u
    let v : KineticL2 := u.toLp 2 (volume : Measure E)
    change P v
    unfold P
    let S := freeKineticInvSqrt (E := E) hrate
    let U := Lp.fourierTransformₗᵢ E ℂ
    have hsq := S.apply_norm_sq_eq_inner_adjoint_left v
    rw [show S.adjoint = S from freeKineticInvSqrt_adjoint hrate] at hsq
    have hspec : ‖S v‖ ^ 2 =
        RCLike.re (∫ ξ, inner ℂ (𝓕 R ξ * 𝓕 u ξ) (𝓕 u ξ)) := by
      rw [hsq]
      apply congrArg (RCLike.re (K := ℂ))
      change inner ℂ (S (S v)) v = _
      rw [← U.inner_map_map, L2.inner_def]
      have hp : U v = (𝓕 u).toLp 2 (volume : Measure E) := SchwartzMap.toLp_fourier_eq u
      have hpu : U v =ᵐ[(volume : Measure E)] (𝓕 u : 𝓢(E, ℂ)) :=
        hp.symm ▸ (𝓕 u).coeFn_toLp (by norm_num) (volume : Measure E)
      apply integral_congr_ae
      filter_upwards [fourier_freeKineticInvSqrt_sq hrate v, hpu] with ξ hs hu
      change inner ℂ (U (S (S v)) ξ) (U v ξ) =
        inner ℂ (𝓕 R ξ * 𝓕 u ξ) (𝓕 u ξ)
      rw [hs, hu, hmult ξ]
    have hR : Integrable R := hr.ofReal
    have hdouble :
        (∫ x, inner ℂ ((R ⋆[ContinuousLinearMap.mul ℂ ℂ] (u : E → ℂ)) x) (u x)) =
          ∫ z, r (z.2 - z.1) • inner ℂ (u z.1) (u z.2) ∂(volume : Measure E).prod volume :=
      integral_inner_convolution_eq_double hr u
    rw [hspec, ← integral_inner_convolution_schwartz_eq_fourier hR u, hdouble]
    apply congrArg (RCLike.re (K := ℂ))
    exact integral_congr_ae <| by
      have hu := u.coeFn_toLp (p := 2) (by norm_num) (volume : Measure E)
      filter_upwards [
        (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E)) (ν := volume)).ae hu,
        (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E)) (ν := volume)).ae hu]
        with z hz₁ hz₂
      exact congrArg (fun t : ℂ ↦ r (z.2 - z.1) • t) (congrArg₂ (inner ℂ) hz₁.symm hz₂.symm)

end Euclidean

end C187
