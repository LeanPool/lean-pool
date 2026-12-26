/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.BlockProfileJoin

/-! # Pointwise bounds for the physical spectral profile

Relate the output and input matrix spectral profiles at the moving thresholds in equations
(4.3) and (5.2).
-/

@[expose] public section

noncomputable section
open Matrix C003B.QuantumEntropy
open scoped MatrixOrder ComplexOrder

namespace C149.BlockProfileJoin

/-- The source's moving input threshold is precisely `exp (-E(L))`. -/
theorem threshold_exp_energy (L : ℝ) (hL : 0 < L) :
    Real.exp (-C149.thresholdEnergy L) = Real.exp (-L) * L^3 := by
  calc
    Real.exp (-C149.thresholdEnergy L) =
        Real.exp (-L + 3 * Real.log L) := by
      congr 1
      simp only [C149.thresholdEnergy]
      ring
    _ = Real.exp (-L) * Real.exp (3 * Real.log L) := Real.exp_add _ _
    _ = Real.exp (-L) * L^3 := by
      rw [show (3 : ℝ) * Real.log L = (3 : ℕ) * Real.log L by norm_num,
        Real.exp_natCast_mul, Real.exp_log hL]

/-- Equation (4.3) with both sides expressed as the actual output and
input matrix spectral profiles at the source's moving thresholds. -/
theorem physical_profile_finite_bound
    {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]
    (c m M L : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (hm : 0 < m) (hmM : m ≤ M) (hL : 6 ≤ L)
    (hεm : Real.exp (-L) * L ^ 3 < m / 2)
    (A B C₀ C₁ : Matrix k k ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (hTrC : C003B.PositiveTrace.rTr (C149.PhysicalHS.reference C₀ C₁) = 1)
    (hlo : (m : ℂ) • (1 : Matrix k k ℂ) ≤ A + B)
    (hhi : A + B ≤ (M : ℂ) • (1 : Matrix k k ℂ)) :
    let ε := Real.exp (-L)*L^3
    let q := (M-m)/(M+m)+4*ε/(M+m)
    let S := C149.PhysicalHS.reference A B
    let C := C149.PhysicalHS.reference C₀ C₁
    let Z := C149.PhysicalHS.cqVectors (k:=k) c
    let _T := Z*S*Zᴴ
    let R := Z*C*Zᴴ
    C149.ProfileIntegral.matrixLowProfile
      ((C149.PhysicalHS.reference_posSemidef hA hB).mul_mul_conjTranspose_same Z).isHermitian
      R L ≤
      (1+1/L)*((1-c^2)/(1-c^2*q^2))*
        C149.ProfileIntegral.matrixLowProfile
          (C149.PhysicalHS.reference_posSemidef hA hB).isHermitian
          C (C149.thresholdEnergy L) +
        (1+(1/L)⁻¹)*(Real.exp (-L)/((1-c)*ε)) := by
  intro ε q S C Z _T R
  have hLpos : 0 < L := by linarith
  have hεpos : 0 < ε := by
    dsimp [ε]
    positivity
  have hαpos : 0 < 1/L := one_div_pos.mpr hLpos
  have htpos : 0 < Real.exp (-L) := Real.exp_pos _
  have h43 := C149.ThresholdJoin.cq_finite_threshold_bound
    c m M ε (Real.exp (-L)) (1/L) hc hc1 hm hmM hεpos hεm
    htpos.le hαpos A B C₀ C₁ hA hB hC₀ hC₁ hTrC hlo hhi
  have hInput :
      C003B.PositiveTrace.rTr
        (C * C149.ThresholdMass.inputProjection
          (C149.CrossNorm.lowColumns hA.isHermitian ε)
          (C149.CrossNorm.lowColumns hB.isHermitian ε)) =
        C149.ProfileIntegral.matrixLowProfile
          (C149.PhysicalHS.reference_posSemidef hA hB).isHermitian
          C (C149.thresholdEnergy L) := by
    rw [C149.BlockProfileJoin.actual_input_projection_spectral A B hA hB ε]
    unfold C149.ProfileIntegral.matrixLowProfile
    rw [C149.BlockProfileJoin.threshold_exp_energy L hLpos]
  change
    C003B.PositiveTrace.rTr
      (R * C149.SpectralGap.lowSpectralProjection
        ((C149.PhysicalHS.reference_posSemidef hA hB).mul_mul_conjTranspose_same Z).isHermitian
        (Real.exp (-L))) ≤
      (1+1/L)*((1-c^2)/(1-c^2*q^2))*
        C003B.PositiveTrace.rTr
          (C * C149.ThresholdMass.inputProjection
            (C149.CrossNorm.lowColumns hA.isHermitian ε)
            (C149.CrossNorm.lowColumns hB.isHermitian ε)) +
      (1+(1/L)⁻¹)*(Real.exp (-L)/((1-c)*ε)) at h43
  rw [hInput] at h43
  exact h43

/-- Source DRE24 equation (5.2) in the actual binary CQ matrix model.
The low input profile is the literal spectral projector of the block reference;
`B_*` and both error terms have their source constants. The source's eventual
integration and entropy conversion are separate theorems. -/
theorem physical_profile_pointwise_5_2
    {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]
    (c m M L : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (hm : 0 < m) (hmM : m ≤ M) (hL : 6 ≤ L)
    (hεm : Real.exp (-L) * L ^ 3 < m / 2)
    (A B C₀ C₁ : Matrix k k ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (hTrC : C003B.PositiveTrace.rTr (C149.PhysicalHS.reference C₀ C₁) = 1)
    (hlo : (m : ℂ) • (1 : Matrix k k ℂ) ≤ A + B)
    (hhi : A + B ≤ (M : ℂ) • (1 : Matrix k k ℂ)) :
    let ε := Real.exp (-L)*L^3
    let r := (M-m)/(M+m)
    let _q := r+4*ε/(M+m)
    let b := (1-c^2)/(1-c^2*r^2)
    let Bstar := 8*c^2/((1-c^2)*(M+m))
    let S := C149.PhysicalHS.reference A B
    let C := C149.PhysicalHS.reference C₀ C₁
    let Z := C149.PhysicalHS.cqVectors (k:=k) c
    let _T := Z*S*Zᴴ
    let R := Z*C*Zᴴ
    C149.ProfileIntegral.matrixLowProfile
      ((C149.PhysicalHS.reference_posSemidef hA hB).mul_mul_conjTranspose_same Z).isHermitian
      R L ≤
      b*(1+1/L)*
        C149.ProfileIntegral.matrixLowProfile
          (C149.PhysicalHS.reference_posSemidef hA hB).isHermitian
          C (C149.thresholdEnergy L) +
      Bstar*(1+1/L)*Real.exp (-L)*L^3 +
      (1-c)⁻¹*(1/L^3+1/L^2) := by
  intro ε r q b Bstar S C Z _T R
  have hLpos : 0 < L := by linarith
  have hεpos : 0 < ε := by dsimp [ε]; positivity
  have hsum : 0 < M+m := by linarith
  have ha : 0 < 1-c^2 := by nlinarith
  have hBstar : 0 ≤ Bstar := by
    dsimp [Bstar]
    positivity
  have hCpsd : C.PosSemidef := C149.PhysicalHS.reference_posSemidef hC₀ hC₁
  have hf := C149.ProfileIntegral.matrixLowProfile_zero_one
    (C149.PhysicalHS.reference_posSemidef hA hB).isHermitian
    hCpsd hTrC (C149.thresholdEnergy L)
  let f : ℝ := C149.ProfileIntegral.matrixLowProfile
    (C149.PhysicalHS.reference_posSemidef hA hB).isHermitian
    C (C149.thresholdEnergy L)
  have hf0 : 0 ≤ f := hf.1
  have hf1 : f ≤ 1 := hf.2
  have hCoeff := threshold_coefficient_bound c m M ε hc hc1 hm hmM
    hεpos.le hεm
  change (1-c^2)/(1-c^2*q^2) ≤ b+Bstar*ε at hCoeff
  have hFinite := physical_profile_finite_bound c m M L hc hc1 hm hmM hL hεm
    A B C₀ C₁ hA hB hC₀ hC₁ hTrC hlo hhi
  change C149.ProfileIntegral.matrixLowProfile
      ((C149.PhysicalHS.reference_posSemidef hA hB).mul_mul_conjTranspose_same Z).isHermitian
      R L ≤
    (1+1/L)*((1-c^2)/(1-c^2*q^2))*f +
    (1+(1/L)⁻¹)*(Real.exp (-L)/((1-c)*ε)) at hFinite
  have hCore : ((1-c^2)/(1-c^2*q^2))*f ≤ b*f+Bstar*ε := by
    have h1 := mul_le_mul_of_nonneg_right hCoeff hf0
    have h2 : Bstar*ε*f ≤ Bstar*ε :=
      mul_le_of_le_one_right (mul_nonneg hBstar hεpos.le) hf1
    nlinarith [h1,h2]
  have hWeight : 0 ≤ 1+1/L := by positivity
  have hWeighted :
      (1+1/L)*((1-c^2)/(1-c^2*q^2))*f ≤
        b*(1+1/L)*f+Bstar*(1+1/L)*ε := by
    have h := mul_le_mul_of_nonneg_left hCore hWeight
    nlinarith [h]
  have hError :
      (1+(1/L)⁻¹)*(Real.exp (-L)/((1-c)*ε)) =
      (1-c)⁻¹*(1/L^3+1/L^2) := by
    dsimp [ε]
    have hcn : 1-c ≠ 0 := ne_of_gt (sub_pos.mpr hc1)
    have hLn : L ≠ 0 := ne_of_gt hLpos
    have htn : Real.exp (-L) ≠ 0 := ne_of_gt (Real.exp_pos _)
    field_simp [hcn,hLn,htn]
  calc
    _ ≤ (1+1/L)*((1-c^2)/(1-c^2*q^2))*f +
          (1+(1/L)⁻¹)*(Real.exp (-L)/((1-c)*ε)) := hFinite
    _ ≤ b*(1+1/L)*f+Bstar*(1+1/L)*ε+
          (1-c)⁻¹*(1/L^3+1/L^2) := by
      rw [hError]
      gcongr
    _ = _ := by dsimp [f, ε]; ring


end C149.BlockProfileJoin
