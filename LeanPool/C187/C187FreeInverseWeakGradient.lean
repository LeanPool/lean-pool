/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187FreeKineticFactor
public import LeanPool.C187.C187WeakFourier

/-! The actual weak coordinate derivatives of the real-part free resolvent. -/

@[expose] public section

open MeasureTheory LineDeriv
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace C187

variable {ι : Type*} [Fintype ι]

local notation "X" => EuclideanSpace ℝ ι
local notation "KineticL2" => Lp ℂ 2 (volume : Measure X)

/-- The symbol of the actual coordinate derivative with the library's Fourier convention. -/
noncomputable def freeWeakCoordinateSymbol (i : ι) (ξ : X) : ℂ :=
  ((2 * Real.pi * inner ℝ ξ (EuclideanSpace.basisFun ι ℝ i) : ℝ) : ℂ) * Complex.I

private theorem freeWeakCoordinateSymbol_conj (i : ι) (ξ : X) :
    conj (freeWeakCoordinateSymbol i ξ) = -freeWeakCoordinateSymbol i ξ := by
  simp only [freeWeakCoordinateSymbol, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

private theorem freeWeakCoordinateMultiplier_bound {rate : ℝ} (hrate : 0 < rate)
    (i : ι) (ξ : X) :
    ‖freeWeakCoordinateSymbol i ξ * ((freeKineticSymbol rate ξ : ℝ) : ℂ)⁻¹‖ ≤
      (2 * Real.pi) * (rate⁻¹ + (2 * Real.pi ^ 2)⁻¹) := by
  let c : ℝ := 2 * Real.pi ^ 2
  let k := freeKineticSymbol rate ξ
  have hc : 0 < c := by dsimp [c]; positivity
  have hk : k = rate + c * ‖ξ‖ ^ 2 := rfl
  have hkp : 0 < k := by rw [hk]; positivity
  have hratek : rate ≤ k := by rw [hk]; exact le_add_of_nonneg_right (by positivity)
  have hck : c * ‖ξ‖ ^ 2 ≤ k := by rw [hk]; exact le_add_of_nonneg_left hrate.le
  have hunit : 1 ≤ rate⁻¹ * k := by
    rw [← inv_mul_cancel₀ hrate.ne']
    exact mul_le_mul_of_nonneg_left hratek (inv_nonneg.mpr hrate.le)
  have hquad : ‖ξ‖ ^ 2 ≤ c⁻¹ * k := by
    calc
      _ = c⁻¹ * (c * ‖ξ‖ ^ 2) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hck (inv_nonneg.mpr hc.le)
  have hlin : ‖ξ‖ ≤ 1 + ‖ξ‖ ^ 2 := by
    nlinarith only [norm_nonneg ξ, sq_nonneg (‖ξ‖ - 1)]
  have hratio : ‖ξ‖ / k ≤ rate⁻¹ + c⁻¹ := (div_le_iff₀ hkp).mpr (by
    rw [add_mul]
    exact hlin.trans (add_le_add hunit hquad))
  have hcoord : |inner ℝ ξ (EuclideanSpace.basisFun ι ℝ i)| ≤ ‖ξ‖ := by
    simpa only [(EuclideanSpace.basisFun ι ℝ).norm_eq_one, mul_one] using
      abs_real_inner_le_norm ξ (EuclideanSpace.basisFun ι ℝ i)
  have hsym : ‖freeWeakCoordinateSymbol i ξ‖ ≤ (2 * Real.pi) * ‖ξ‖ := by
    rw [freeWeakCoordinateSymbol, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ 2 * Real.pi by positivity)]
    exact mul_le_mul_of_nonneg_left hcoord (by positivity)
  change ‖freeWeakCoordinateSymbol i ξ * ((k : ℝ) : ℂ)⁻¹‖ ≤
    (2 * Real.pi) * (rate⁻¹ + c⁻¹)
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hkp]
  calc
    _ ≤ ((2 * Real.pi) * ‖ξ‖) * k⁻¹ :=
      mul_le_mul_of_nonneg_right hsym (inv_nonneg.mpr hkp.le)
    _ = (2 * Real.pi) * (‖ξ‖ / k) := by rw [div_eq_mul_inv, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hratio (by positivity)

/-- Build the differentiated inverse Fourier image from a genuinely bounded
multiplier applied to the original input. No output-domain hypothesis is needed. -/
theorem exists_freeSquaredMultiplier_fourier_coordinate {rate : ℝ} (hrate : 0 < rate)
    (f : KineticL2) (i : ι) :
    ∃ d : KineticL2, ((𝓕 d : KineticL2) : X → ℂ) =ᵐ[volume]
      (fun ξ ↦ freeWeakCoordinateSymbol i ξ *
        (𝓕 (freeKineticInvSqrt (E := X) hrate
          (freeKineticInvSqrt (E := X) hrate f))) ξ) := by
  let F := Lp.fourierTransformₗᵢ X ℂ
  let S : KineticL2 →L[ℂ] KineticL2 := freeKineticInvSqrt (E := X) hrate
  let m (ξ : X) := freeWeakCoordinateSymbol i ξ *
    ((freeKineticSymbol rate ξ : ℝ) : ℂ)⁻¹
  let g (ξ : X) := m ξ * F f ξ
  let C := (2 * Real.pi) * (rate⁻¹ + (2 * Real.pi ^ 2)⁻¹)
  have hm : Measurable m := by
    dsimp [m, freeWeakCoordinateSymbol, freeKineticSymbol]
    fun_prop
  have hLp : MemLp g 2 volume := by
    refine (Lp.memLp (F f)).of_le_mul (c := C)
      (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (F f))) ?_
    exact ae_of_all _ fun ξ ↦ by
      change ‖m ξ * F f ξ‖ ≤ C * ‖F f ξ‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (freeWeakCoordinateMultiplier_bound hrate i ξ)
        (norm_nonneg _)
  let p : KineticL2 := hLp.toLp g
  refine ⟨F.symm p, ?_⟩
  change (F (F.symm p) : X → ℂ) =ᵐ[volume]
    (fun ξ ↦ freeWeakCoordinateSymbol i ξ * F (S (S f)) ξ)
  rw [F.apply_symm_apply]
  filter_upwards [hLp.coeFn_toLp, fourier_freeKineticInvSqrt_sq hrate f] with ξ hp hs
  change F (S (S f)) ξ = ((freeKineticSymbol rate ξ : ℝ) : ℂ)⁻¹ * F f ξ at hs
  rw [hp, hs]
  exact mul_assoc _ _ _

private theorem fourier_schwartz_toLp_coe (q : 𝓢(X, ℂ)) :
    ((𝓕 (q.toLp 2 volume) : KineticL2) : X → ℂ) =ᵐ[volume] (𝓕 q : 𝓢(X, ℂ)) := by
  rw [SchwartzMap.toLp_fourier_eq]
  exact (𝓕 q).coeFn_toLp (p := 2) (by norm_num) volume

private theorem fourier_schwartz_coordinate (i : ι) (q : 𝓢(X, ℂ)) :
    ((𝓕 ((∂_{EuclideanSpace.basisFun ι ℝ i} q).toLp 2 volume) : KineticL2) : X → ℂ)
      =ᵐ[volume] fun ξ ↦ freeWeakCoordinateSymbol i ξ * (𝓕 (q.toLp 2 volume)) ξ := by
  let e := EuclideanSpace.basisFun ι ℝ i
  have hg : (fun ξ : X ↦ inner ℝ ξ e).HasTemperateGrowth :=
    ((innerSL ℝ).flip e).hasTemperateGrowth
  filter_upwards [fourier_schwartz_toLp_coe (∂_{e} q), fourier_schwartz_toLp_coe q]
    with ξ hD hq
  change (𝓕 ((∂_{e} q).toLp 2 volume)) ξ =
    freeWeakCoordinateSymbol i ξ * (𝓕 (q.toLp 2 volume)) ξ
  rw [hD, hq, SchwartzMap.fourier_lineDerivOp_eq]
  change (2 * (Real.pi : ℂ) * Complex.I) *
    (SchwartzMap.smulLeftCLM ℂ (fun x : X ↦ inner ℝ x e) (𝓕 q)) ξ = _
  rw [SchwartzMap.smulLeftCLM_apply_apply hg, Complex.real_smul]
  unfold freeWeakCoordinateSymbol
  push_cast
  ring

private theorem inner_coordinate_test_of_fourier {u d : KineticL2} (i : ι)
    (hd : ((𝓕 d : KineticL2) : X → ℂ) =ᵐ[volume]
      fun ξ ↦ freeWeakCoordinateSymbol i ξ * (𝓕 u) ξ)
    (q : 𝓢(X, ℂ)) :
    ⟪u, (∂_{EuclideanSpace.basisFun ι ℝ i} q).toLp 2 volume⟫_ℂ =
      -⟪d, q.toLp 2 volume⟫_ℂ := by
  let F := Lp.fourierTransformₗᵢ X ℂ
  let Q : KineticL2 := q.toLp 2 volume
  let DQ : KineticL2 := (∂_{EuclideanSpace.basisFun ι ℝ i} q).toLp 2 volume
  change ⟪u, DQ⟫_ℂ = -⟪d, Q⟫_ℂ
  calc
    _ = ⟪F u, F DQ⟫_ℂ := (F.inner_map_map u DQ).symm
    _ = -⟪F d, F Q⟫_ℂ := by
      rw [L2.inner_def, L2.inner_def, ← integral_neg]
      apply integral_congr_ae
      filter_upwards [hd, fourier_schwartz_coordinate i q] with ξ hD hq
      change F d ξ = freeWeakCoordinateSymbol i ξ * F u ξ at hD
      change F DQ ξ = freeWeakCoordinateSymbol i ξ * F Q ξ at hq
      rw [hq, hD]
      simp only [RCLike.inner_apply, map_mul, freeWeakCoordinateSymbol_conj]
      ring
    _ = _ := congrArg Neg.neg (F.inner_map_map d Q)

private theorem re_inner_schwartz_real_probe (u : KineticL2)
    (q : 𝓢(X, ℂ)) (v : X → ℝ) (hq : ∀ x, q x = (v x : ℂ)) :
    RCLike.re ⟪u, q.toLp 2 volume⟫_ℂ = ∫ x, (u x).re * v x := by
  rw [L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) u (q.toLp 2 volume))]
  apply integral_congr_ae
  filter_upwards [q.coeFn_toLp (p := 2) (by norm_num) volume] with x hx
  rw [hx, hq x]
  simp [RCLike.inner_apply, mul_comm]

private theorem exists_schwartz_real_probe (e : X) (φ : X → ℝ)
    (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ q : 𝓢(X, ℂ), (∀ x, q x = (φ x : ℂ)) ∧
      (∀ x, (∂_{e} q) x = (fderiv ℝ φ x e : ℂ)) := by
  let φC : X → ℂ := Complex.ofRealCLM ∘ φ
  have hsC : ContDiff ℝ ∞ φC := Complex.ofRealCLM.contDiff.comp hs
  have hcC : HasCompactSupport φC := hc.comp_left (map_zero Complex.ofRealCLM)
  let q := hcC.toSchwartzMap hsC
  refine ⟨q, fun _ ↦ rfl, ?_⟩
  intro x
  calc
    _ = fderiv ℝ φC x e := SchwartzMap.lineDerivOp_apply_eq_fderiv e q x
    _ = _ := by
      have hx : DifferentiableAt ℝ φ x := hs.differentiable (by simp) x
      have hcomp : HasFDerivAt φC (Complex.ofRealCLM.comp (fderiv ℝ φ x)) x :=
        Complex.ofRealCLM.hasFDerivAt.comp x hx.hasFDerivAt
      rw [hcomp.fderiv]
      rfl

/-- Inverse Fourier weak testing at a real compactly supported smooth probe.
This applies to the actual real parts of the two constructed L² functions. -/
theorem real_weakCoordinate_of_fourier {u d : KineticL2} (i : ι)
    (hd : ((𝓕 d : KineticL2) : X → ℂ) =ᵐ[volume]
      fun ξ ↦ freeWeakCoordinateSymbol i ξ * (𝓕 u) ξ)
    (φ : X → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, (u x).re * fderiv ℝ φ x (EuclideanSpace.basisFun ι ℝ i)) =
      -(∫ x, (d x).re * φ x) := by
  let e := EuclideanSpace.basisFun ι ℝ i
  let dv (x : X) : ℝ := fderiv ℝ φ x e
  obtain ⟨q, hq, hqD⟩ := exists_schwartz_real_probe e φ hs hc
  let qD : 𝓢(X, ℂ) := ∂_{e} q
  have htest : ⟪u, qD.toLp 2 volume⟫_ℂ = -⟪d, q.toLp 2 volume⟫_ℂ :=
    inner_coordinate_test_of_fourier i hd q
  change (∫ x, (u x).re * dv x) = _
  calc
    _ = (⟪u, qD.toLp 2 volume⟫_ℂ).re :=
      (re_inner_schwartz_real_probe u qD dv hqD).symm
    _ = -(⟪d, q.toLp 2 volume⟫_ℂ).re := by rw [htest, Complex.neg_re]
    _ = _ := congrArg Neg.neg (re_inner_schwartz_real_probe d q φ hq)

/-- Taking the real part of the squared Fourier multiplier gives an actual
real weak-H¹ realization and constructs all its weak partial derivatives. -/
theorem freeSquaredMultiplier_re_hasWeakPartials {rate : ℝ} (hrate : 0 < rate)
    (f : KineticL2) :
    let S : KineticL2 →L[ℂ] KineticL2 := freeKineticInvSqrt (E := X) hrate
    let u : X → ℝ := fun x ↦ (S (S f) x).re
    MemLp u 2 volume ∧ ∃ D : ι → X → ℝ, HasWeakPartials u D ∧
      ∀ i, MemLp (D i) 2 volume := by
  let S : KineticL2 →L[ℂ] KineticL2 := freeKineticInvSqrt (E := X) hrate
  let u := S (S f)
  choose d hd using (fun i ↦ exists_freeSquaredMultiplier_fourier_coordinate hrate f i)
  refine ⟨(Lp.memLp u).re, ⟨fun i x ↦ (d i x).re, ?_, fun i ↦ (Lp.memLp (d i)).re⟩⟩
  intro i φ hs hc
  exact real_weakCoordinate_of_fourier i (hd i) φ hs hc

end C187
