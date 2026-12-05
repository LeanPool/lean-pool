/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187KatoFormBound
public import Mathlib.Analysis.Fourier.LpSpace

/-! # Free kinetic factor -/

@[expose] public section

open MeasureTheory
open scoped ENNReal FourierTransform

namespace C187

theorem memLp_realMultiplier {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {m : X → ℝ} (hm : Measurable m) {C : ℝ} (hC : ∀ x, |m x| ≤ C)
    (f : Lp ℂ 2 μ) : MemLp (fun x ↦ (m x : ℂ) * f x) 2 μ := by
  refine (Lp.memLp f).of_le_mul (c := C)
    ((Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)) ?_
  exact ae_of_all _ fun x ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- Multiplication by a bounded measurable real function on complex L². -/
noncomputable def realMultiplierL2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {m : X → ℝ} (hm : Measurable m) {C : ℝ} (hC : ∀ x, |m x| ≤ C) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := by
  let mulFn (f : Lp ℂ 2 μ) := (memLp_realMultiplier hm hC f).toLp _
  have hrep (f : Lp ℂ 2 μ) : mulFn f =ᵐ[μ] (fun x ↦ (m x : ℂ) * f x) :=
    MemLp.coeFn_toLp _
  let A : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ := {
    toFun := mulFn
    map_add' := fun f g ↦ by
      apply Lp.ext
      filter_upwards [hrep (f + g), hrep f, hrep g, Lp.coeFn_add f g,
        Lp.coeFn_add (mulFn f) (mulFn g)] with x h₀ h₁ h₂ h₃ h₄
      simp only [Pi.add_apply] at h₃ h₄
      rw [h₀, h₃, h₄, h₁, h₂, mul_add]
    map_smul' := fun c f ↦ by
      apply Lp.ext
      filter_upwards [hrep (c • f), hrep f, Lp.coeFn_smul c f,
        Lp.coeFn_smul c (mulFn f)] with x h₀ h₁ h₂ h₃
      simp only [RingHom.id_apply]
      rw [h₀, h₂, h₃]
      change (m x : ℂ) * (c * f x) = c * mulFn f x
      rw [h₁]
      ac_rfl }
  exact A.mkContinuous C fun f ↦ Lp.norm_le_mul_norm_of_ae_le_mul <| (hrep f).mono fun x hx ↦ by
    change ‖mulFn f x‖ ≤ C * ‖f x‖
    rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

theorem coeFn_realMultiplierL2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {m : X → ℝ} (hm : Measurable m) {C : ℝ} (hC : ∀ x, |m x| ≤ C) (f : Lp ℂ 2 μ) :
    realMultiplierL2 hm hC f =ᵐ[μ] (fun x ↦ (m x : ℂ) * f x) :=
  MemLp.coeFn_toLp (memLp_realMultiplier hm hC f)

theorem realMultiplierL2_adjoint {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {m : X → ℝ} (hm : Measurable m) {C : ℝ} (hC : ∀ x, |m x| ≤ C) :
    (realMultiplierL2 hm hC : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ).adjoint =
      realMultiplierL2 hm hC := by
  apply ContinuousLinearMap.isSelfAdjoint_iff'.mp
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_realMultiplierL2 hm hC f, coeFn_realMultiplierL2 hm hC g]
    with x hf hg
  change inner ℂ (realMultiplierL2 hm hC f x) (g x) =
    inner ℂ (f x) (realMultiplierL2 hm hC g x)
  rw [hf, hg, ← smul_eq_mul (m x : ℂ) (f x), ← smul_eq_mul (m x : ℂ) (g x),
    inner_smul_left, inner_smul_right]
  simp

section FreeKinetic

variable {E : Type*} [NormedAddCommGroup E]

/-- The free generator is Δ/2. With the 2π Fourier convention its shifted
negative generator has symbol rate + 2π²‖ξ‖². -/
noncomputable def freeKineticSymbol (rate : ℝ) (ξ : E) : ℝ :=
  rate + 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2

private theorem freeKineticSymbol_pos {rate : ℝ} (hrate : 0 < rate) (ξ : E) :
    0 < freeKineticSymbol rate ξ := by
  unfold freeKineticSymbol
  positivity

theorem inv_sqrt_freeKineticSymbol_bound {rate : ℝ} (hrate : 0 < rate) (ξ : E) :
    |(Real.sqrt (freeKineticSymbol rate ξ))⁻¹| ≤ (Real.sqrt rate)⁻¹ := by
  rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  apply inv_anti₀ (Real.sqrt_pos.mpr hrate)
  apply Real.sqrt_le_sqrt
  unfold freeKineticSymbol
  exact le_add_of_nonneg_right (by positivity)

variable [MeasurableSpace E] [BorelSpace E]

theorem measurable_inv_sqrt_freeKineticSymbol (rate : ℝ) :
    Measurable (fun ξ : E ↦ (Real.sqrt (freeKineticSymbol rate ξ))⁻¹) := by
  unfold freeKineticSymbol
  fun_prop

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "KineticL2" => Lp ℂ 2 (volume : Measure E)

/-- The shifted inverse square root of the free kinetic operator on L²,
defined by the real bounded multiplier in Fourier space. -/
noncomputable def freeKineticInvSqrt {rate : ℝ} (hrate : 0 < rate) :
    Lp (α := E) ℂ 2 →L[ℂ] Lp (α := E) ℂ 2 :=
  let F := Lp.fourierTransformₗᵢ E ℂ
  (F.symm : Lp (α := E) ℂ 2 →L[ℂ] Lp (α := E) ℂ 2) ∘L
    realMultiplierL2 (measurable_inv_sqrt_freeKineticSymbol rate)
      (inv_sqrt_freeKineticSymbol_bound hrate) ∘L
    (F : Lp (α := E) ℂ 2 →L[ℂ] Lp (α := E) ℂ 2)

/-- The inverse square root is self-adjoint for real positive shifts. -/
theorem freeKineticInvSqrt_adjoint {rate : ℝ} (hrate : 0 < rate) :
    (freeKineticInvSqrt (E := E) hrate).adjoint = freeKineticInvSqrt (E := E) hrate := by
  unfold freeKineticInvSqrt
  let F := Lp.fourierTransformₗᵢ E ℂ
  let T := Lp (α := E) ℂ 2
  let M : T →L[ℂ] T := realMultiplierL2 (measurable_inv_sqrt_freeKineticSymbol rate)
    (inv_sqrt_freeKineticSymbol_bound hrate)
  change ((F.symm : T →L[ℂ] T) ∘L M ∘L (F : T →L[ℂ] T)).adjoint = _
  change _ = ((F.symm : T →L[ℂ] T) ∘L M ∘L (F : T →L[ℂ] T))
  have hFs : ContinuousLinearMap.adjoint
      (F.symm : Lp (α := E) ℂ 2 →L[ℂ] Lp (α := E) ℂ 2) = F :=
    F.symm.adjoint_eq_symm.trans (by simp)
  have hM : M.adjoint = M := realMultiplierL2_adjoint _ _
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, F.adjoint_eq_symm,
      hFs, hM,
    ContinuousLinearMap.comp_assoc]

/-- The square of the inverse square root has the free resolvent symbol. -/
theorem fourier_freeKineticInvSqrt_sq {rate : ℝ} (hrate : 0 < rate)
    (f : KineticL2) :
    let F := Lp.fourierTransformₗᵢ E ℂ
    let S : KineticL2 →L[ℂ] KineticL2 := freeKineticInvSqrt (E := E) hrate
    let g : E → ℂ := (F f : KineticL2)
    let h : E → ℂ := (F (S (S f)) : KineticL2)
    ∀ᵐ ξ : E ∂(volume : Measure E), h ξ = ((freeKineticSymbol rate ξ : ℝ) : ℂ)⁻¹ * g ξ := by
  let F := Lp.fourierTransformₗᵢ E ℂ
  let M : Lp (α := E) ℂ 2 →L[ℂ] Lp (α := E) ℂ 2 :=
    realMultiplierL2 (measurable_inv_sqrt_freeKineticSymbol rate)
      (inv_sqrt_freeKineticSymbol_bound hrate)
  have hF (v : Lp (α := E) ℂ 2) : F (freeKineticInvSqrt (E := E) hrate v) = M (F v) := by
    change F (F.symm (M (F v))) = M (F v)
    exact F.apply_symm_apply (M (F v))
  change (F (freeKineticInvSqrt (E := E) hrate
    (freeKineticInvSqrt (E := E) hrate f)) : E → ℂ) =ᵐ[volume] _
  rw [hF, hF]
  have hm (v : Lp (α := E) ℂ 2) :
      M v =ᵐ[(volume : Measure E)]
        (fun ξ : E ↦ (((Real.sqrt (freeKineticSymbol rate ξ))⁻¹ : ℝ) : ℂ) * v ξ) := by
    unfold M
    exact coeFn_realMultiplierL2 (μ := (volume : Measure E))
      (measurable_inv_sqrt_freeKineticSymbol (E := E) rate)
      (inv_sqrt_freeKineticSymbol_bound (E := E) hrate) v
  filter_upwards [hm (M (F f)), hm (F f)] with ξ h₁ h₂
  rw [h₁, h₂, ← mul_assoc, ← Complex.ofReal_mul,
    ← mul_inv, ← pow_two, Real.sq_sqrt (freeKineticSymbol_pos hrate ξ).le, Complex.ofReal_inv]

/-- The shifted kinetic square-root domain is read from the Fourier transform. -/
noncomputable def freeKineticSqrtFrequency (rate : ℝ) (u : KineticL2) : E → ℂ :=
  let F := Lp.fourierTransformₗᵢ E ℂ
  let g : E → ℂ := (F u : KineticL2)
  fun ξ : E ↦ (Real.sqrt (freeKineticSymbol rate ξ) : ℂ) * g ξ

/-- The squared norm of the shifted kinetic square root in Fourier variables. -/
noncomputable def freeKineticShiftedEnergy (rate : ℝ) (u : KineticL2) : ℝ≥0∞ :=
  let F := Lp.fourierTransformₗᵢ E ℂ
  let g : E → ℂ := (F u : KineticL2)
  ∫⁻ ξ : E, ENNReal.ofReal (freeKineticSymbol rate ξ) * ‖g ξ‖ₑ ^ 2 ∂(volume : Measure E)

/-- A test state in the shifted square-root domain has a preimage under the
bounded inverse square root with exactly its shifted Fourier energy. -/
theorem exists_freeKineticInvSqrt_preimage {rate : ℝ} (hrate : 0 < rate)
    (u : KineticL2) (hu : MemLp (freeKineticSqrtFrequency (E := E) rate u) 2 (volume : Measure E)) :
    ∃ v : KineticL2, freeKineticInvSqrt (E := E) hrate v = u ∧
      ENNReal.ofReal (‖v‖ ^ 2) = freeKineticShiftedEnergy (E := E) rate u := by
  let F := Lp.fourierTransformₗᵢ E ℂ
  let k (ξ : E) := Real.sqrt (freeKineticSymbol rate ξ)
  change MemLp (fun ξ : E ↦ (k ξ : ℂ) * F u ξ) 2 (volume : Measure E) at hu
  let h : Lp (α := E) ℂ 2 := hu.toLp (fun ξ : E ↦ (k ξ : ℂ) * F u ξ)
  have hrep : h =ᵐ[(volume : Measure E)] (fun ξ : E ↦ (k ξ : ℂ) * F u ξ) :=
    MemLp.coeFn_toLp hu
  refine ⟨F.symm h, ?_, ?_⟩
  · change F.symm (realMultiplierL2 (measurable_inv_sqrt_freeKineticSymbol rate)
      (inv_sqrt_freeKineticSymbol_bound hrate) (F (F.symm h))) = u
    rw [F.apply_symm_apply]
    apply F.injective
    rw [F.apply_symm_apply]
    apply Lp.ext
    filter_upwards [coeFn_realMultiplierL2 (μ := (volume : Measure E))
      (measurable_inv_sqrt_freeKineticSymbol (E := E) rate)
      (inv_sqrt_freeKineticSymbol_bound (E := E) hrate) h, hrep] with ξ h₁ h₂
    change _ = (F u) ξ
    rw [h₁]
    change ((↑((k ξ)⁻¹ : ℝ) : ℂ) * h ξ) = _
    rw [h₂, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀, Complex.ofReal_one, one_mul]
    exact (Real.sqrt_pos.mpr (freeKineticSymbol_pos hrate ξ)).ne'
  · rw [F.symm.norm_map, ← lintegral_enorm_sq_eq_ofReal_norm_sq h]
    unfold freeKineticShiftedEnergy
    apply lintegral_congr_ae
    filter_upwards [hrep] with ξ hξ
    rw [hξ, eNorm_mul, mul_pow]
    congr 1
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt (freeKineticSymbol_pos hrate ξ).le]

end FreeKinetic

end C187
