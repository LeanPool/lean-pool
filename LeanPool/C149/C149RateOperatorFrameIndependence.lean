/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralRateOperators
public import LeanPool.C149.C149.DRE43AmbientBonus

/-! Pointwise ambient formulas show that even threshold-dependent choices of
orthonormal frames give exactly the printed B_i integrals. -/

@[expose] public section


noncomputable section
open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder BigOperators Matrix.Norms.L2Operator
namespace C149.RateOperatorFrameIndependence
open C149.GeneralOperatorDensity C149.GeneralRateOperators
open C149.DRE43AmbientBonus C149.DRE43ThresholdSupport C149.DRE43GramCompression

variable {H I J K L : Type*} [Fintype H] [DecidableEq H]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]

/-- Basis-free form of the literal first diagonal inverse-Gram lift. -/
theorem density0_eq_ambient (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (U : Matrix H I ℂ) (V : Matrix H J ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    labelDensity0 c U V = (1-c^2) •
      (((1:Matrix H H ℂ)-c^2 • ((U*Uᴴ)*(V*Vᴴ)*(U*Uᴴ)))⁻¹-1+U*Uᴴ) := by
  let S := Uᴴ*V
  have hc2 : c^2<1 := by nlinarith
  obtain ⟨h0,h1⟩ := overlap_contractions U V hU hV
  obtain ⟨d0,d1⟩ := C149.TwoEigenvalueBonus.dualGram_inverse_diagonals S c 1 hc2
    (by nlinarith) (by simpa only [one_pow,one_smul] using h0)
    (by simpa only [one_pow,one_smul] using h1)
  have hl := inverse_lift_frame U V hU hV c hc hc1
  unfold frameProjection at hl
  rw [hl]
  change U*((gram c S)⁻¹).toBlocks₁₁*Uᴴ=_
  rw [show gram c S=C149.TwoEigenvalueBonus.dualGram c S from rfl,d0]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_one]
  module

/-- Basis-free form of the literal second diagonal inverse-Gram lift. -/
theorem density1_eq_ambient (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (U : Matrix H I ℂ) (V : Matrix H J ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    labelDensity1 c U V = (1-c^2) •
      (((1:Matrix H H ℂ)-c^2 • ((V*Vᴴ)*(U*Uᴴ)*(V*Vᴴ)))⁻¹-1+V*Vᴴ) := by
  let S := Uᴴ*V
  have hc2 : c^2<1 := by nlinarith
  obtain ⟨h0,h1⟩ := overlap_contractions U V hU hV
  obtain ⟨d0,d1⟩ := C149.TwoEigenvalueBonus.dualGram_inverse_diagonals S c 1 hc2
    (by nlinarith) (by simpa only [one_pow,one_smul] using h0)
    (by simpa only [one_pow,one_smul] using h1)
  have hl := inverse_lift_frame V U hV hU c hc hc1
  unfold frameProjection at hl
  rw [hl]
  change V*((gram c S)⁻¹).toBlocks₂₂*Vᴴ=_
  rw [show gram c S=C149.TwoEigenvalueBonus.dualGram c S from rfl,d1]
  simp only [S,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one]
  module

omit [DecidableEq H] in
/-- Both actual ambient densities are independent of the column types or
orthonormal basis once their two range projectors agree. -/
theorem densities_eq_of_projectors (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (U : Matrix H I ℂ) (V : Matrix H J ℂ) (E : Matrix H K ℂ) (F : Matrix H L ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hE : Eᴴ * E = 1) (hF : Fᴴ * F = 1)
    (hp : U * Uᴴ = E * Eᴴ) (hq : V * Vᴴ = F * Fᴴ) :
    labelDensity0 c U V=labelDensity0 c E F ∧
      labelDensity1 c U V=labelDensity1 c E F := by
  classical
  rw [density0_eq_ambient c hc hc1 U V hU hV,density0_eq_ambient c hc hc1 E F hE hF,
    density1_eq_ambient c hc hc1 U V hU hV,density1_eq_ambient c hc hc1 E F hE hF,
    hp,hq]
  exact ⟨rfl,rfl⟩

/-- Arbitrary threshold-dependent orthonormal frames of the two canonical
spectral ranges give exactly the printed two integrals. The dimensions may
change at every threshold, including empty ranges. -/
theorem B_eq_integrals_of_threshold_frames
    (A B : ℝ → Type*) [∀ t, Fintype (A t)] [∀ t, DecidableEq (A t)]
    [∀ t, Fintype (B t)] [∀ t, DecidableEq (B t)]
    (c beta : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ)
    (U : (t : ℝ) → Matrix H (A t) ℂ) (V : (t : ℝ) → Matrix H (B t) ℂ)
    (hU : ∀ t, (U t)ᴴ * U t = 1) (hV : ∀ t, (V t)ᴴ * V t = 1)
    (hp : ∀ t, U t * (U t)ᴴ = cutFrame F0 (rateCut g0 t) * (cutFrame F0 (rateCut g0 t))ᴴ)
    (hq : ∀ t, V t * (V t)ᴴ = cutFrame F1 (rateCut g1 t) * (cutFrame F1 (rateCut g1 t))ᴴ) :
    B0 c beta F0 F1 g0 g1=(∫ t in 0..beta, labelDensity0 c (U t) (V t)) ∧
      B1 c beta F0 F1 g0 g1=(∫ t in 0..beta, labelDensity1 c (U t) (V t)) := by
  constructor
  · apply intervalIntegral.integral_congr
    intro t _
    exact ((densities_eq_of_projectors c hc hc1 (U t) (V t) _ _ (hU t) (hV t)
      (cutFrame_isometry F0 _) (cutFrame_isometry F1 _) (hp t) (hq t)).1).symm
  · apply intervalIntegral.integral_congr
    intro t _
    exact ((densities_eq_of_projectors c hc hc1 (U t) (V t) _ _ (hU t) (hV t)
      (cutFrame_isometry F0 _) (cutFrame_isometry F1 _) (hp t) (hq t)).2).symm

end C149.RateOperatorFrameIndependence
