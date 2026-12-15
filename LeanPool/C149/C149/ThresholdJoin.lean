/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.ThresholdFloor
public import LeanPool.C149.C149.SpectralGapCQ

/-! # Finite threshold bound

Combine the spectral floor and the CQ gap for the actual low spectral subspaces.
-/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace C149.ThresholdJoin

variable {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]

/-- DRE24 finite-threshold inequality (4.3) for the literal binary CQ output,
actual low spectral subspaces of the two reference blocks, and arbitrary
singular, noncommuting positive input and signal blocks. -/
theorem cq_finite_threshold_bound
    (c m M eps t α : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (hm : 0 < m) (hmM : m ≤ M) (heps : 0 < eps) (hepsm : eps < m / 2)
    (ht : 0 ≤ t) (hα : 0 < α)
    (A B C₀ C₁ : Matrix k k ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (hTrC : C003B.PositiveTrace.rTr (C149.PhysicalHS.reference C₀ C₁) = 1)
    (hlo : (m : ℂ) • (1 : Matrix k k ℂ) ≤ A + B)
    (hhi : A + B ≤ (M : ℂ) • (1 : Matrix k k ℂ)) :
    let U := C149.CrossNorm.lowColumns hA.isHermitian eps
    let V := C149.CrossNorm.lowColumns hB.isHermitian eps
    let q := (M-m)/(M+m)+4*eps/(M+m)
    let Z := C149.PhysicalHS.cqVectors (k:=k) c
    let R := Z * C149.PhysicalHS.reference C₀ C₁ * Zᴴ
    let Pout := C149.SpectralGap.lowSpectralProjection
      ((C149.PhysicalHS.reference_posSemidef hA hB).mul_mul_conjTranspose_same Z).isHermitian t
    C003B.PositiveTrace.rTr (R * Pout) ≤
      (1+α) * ((1-c^2)/(1-c^2*q^2)) *
        C003B.PositiveTrace.rTr
          (C149.PhysicalHS.reference C₀ C₁ *
            C149.ThresholdMass.inputProjection U V) +
      (1+α⁻¹) * (t/((1-c)*eps)) := by
  intro U V q Z R Pout
  let H : Matrix (k ⊕ k) (C149.CrossNorm.LowIndex hA.isHermitian eps ⊕
      C149.CrossNorm.LowIndex hB.isHermitian eps) ℂ :=
        C149.DualGram.helperColumns U V
  let P : Matrix (k ⊕ k) (k ⊕ k) ℂ := C149.ThresholdMass.inputProjection U V
  let D : Matrix (k ⊕ k) (k ⊕ k) ℂ := (Zᴴ)⁻¹
  let W := C149.DualGram.dualColumns Z U V
  let Pw := C149.ThresholdMass.rangeProjection W
  let S := C149.PhysicalHS.reference A B
  have hU : Uᴴ*U=1 := C149.CrossNorm.lowColumns_isometry hA.isHermitian eps
  have hV : Vᴴ*V=1 := C149.CrossNorm.lowColumns_isometry hB.isHermitian eps
  have hHH : Hᴴ * H = 1 := by
    simp [H, C149.DualGram.helperColumns, fromBlocks_conjTranspose,
      fromBlocks_multiply, fromBlocks_one, hU, hV]
  have hP : P.IsHermitian := by
    change (H*Hᴴ)ᴴ = H*Hᴴ
    simp [conjTranspose_mul]
  have hP2 : P*P=P := by
    change (H*Hᴴ)*(H*Hᴴ)=H*Hᴴ
    calc
      (H*Hᴴ)*(H*Hᴴ) = H*(Hᴴ*H)*Hᴴ := by simp only [Matrix.mul_assoc]
      _ = H*Hᴴ := by rw [hHH]; simp
  have hSfloor : eps • (1-P) ≤ S := by
    simpa only [P, S, U, V] using
      C149.ThresholdFloor.actual_input_projection_floor A B hA hB eps
  have horders := C149.CrossNorm.low_cross_gram_order A B hA hB
    m M eps hm hmM heps.le hlo hhi
  have hd := C149.CrossNorm.low_cross_denominator_pos c m M eps
    hc hc1 hm hmM heps.le hepsm
  have hG : IsUnit (Wᴴ*W) :=
    C149.ThresholdMass.physical_dual_gram_isUnit c q hc.le hc1 U V hU hV hd horders.1
  have hPw : Pw.IsHermitian := C149.ThresholdMass.rangeProjection_hermitian W
  have hPw2 : Pw*Pw=Pw := C149.ThresholdMass.rangeProjection_idempotent W hG
  have hZ : IsUnit Z := C149.PhysicalHS.cqVectors_isUnit hc.le hc1
  have hDinv : D*Zᴴ=1 := C149.SpectralGapCQ.inverseAdjoint_mul hZ
  have hWrange : (1-Pw)*D*P=0 := by
    have hcontains := C149.ThresholdMass.rangeProjection_contains W hG
    calc
      _ = ((1-Pw)*W)*Hᴴ := by
        simp only [P, C149.ThresholdMass.inputProjection, W,
          C149.DualGram.dualColumns, H, D, Matrix.mul_assoc]
      _ = 0 := by rw [hcontains]; simp
  have hDnorm : ‖D‖^2 ≤ (1-c)⁻¹ :=
    C149.SpectralGapCQ.cqVectors_inverseAdjoint_norm_sq_le hc.le hc1
  have hk : 0 < (1-c)⁻¹ := inv_pos.mpr (sub_pos.mpr hc1)
  have hSpsd : S.PosSemidef := C149.PhysicalHS.reference_posSemidef hA hB
  have hgap0 := C149.SpectralGap.actual_output_spectral_gap
    hP hP2 hPw hPw2 heps hk ht hSfloor hDinv hWrange hDnorm
    (hSpsd.mul_mul_conjTranspose_same Z).isHermitian
  have hgap : ‖(1-Pw)*Pout‖^2 ≤ t/((1-c)*eps) := by
    simpa only [Pout, S, Z, div_inv_eq_mul, mul_comm eps] using hgap0
  have hPout : Pout.IsHermitian := by
    exact C003B.BlockGap.spectralProjection_hermitian
      (hSpsd.mul_mul_conjTranspose_same Z).isHermitian _
  have hPout2 : Pout*Pout=Pout := by
    exact C003B.BlockGap.spectralProjection_idempotent
      (hSpsd.mul_mul_conjTranspose_same Z).isHermitian _
  have hR : R.PosSemidef :=
    (C149.PhysicalHS.reference_posSemidef hC₀ hC₁).mul_mul_conjTranspose_same Z
  have hRtr : C003B.PositiveTrace.rTr R = 1 := by
    change (Matrix.trace R).re = 1
    rw [C149.PhysicalHS.cq_pinched_trace C₀ C₁ hc.le hc1]
    exact hTrC
  have hζ : 0 ≤ t/((1-c)*eps) :=
    div_nonneg ht (mul_nonneg (sub_nonneg.mpr hc1.le) heps.le)
  have hOrder := C149.ProjectionOrder.projection_trace_of_gap
    hPout hPout2 hPw hPw2 hR hRtr hζ hα hgap
  have hMass := C149.ThresholdMass.physical_low_mass_bound c q hc.le hc1 U V hU hV
    C₀ C₁ hC₀ hC₁ hd horders.1 horders.2
  have hMass' : C003B.PositiveTrace.rTr (R*Pw) ≤
      ((1-c^2)/(1-c^2*q^2)) *
        C003B.PositiveTrace.rTr (C149.PhysicalHS.reference C₀ C₁ * P) := hMass
  calc
    _ ≤ (1+α)*C003B.PositiveTrace.rTr (R*Pw) +
      (1+α⁻¹)*(t/((1-c)*eps)) := hOrder
    _ ≤ (1+α)*(((1-c^2)/(1-c^2*q^2)) *
        C003B.PositiveTrace.rTr (C149.PhysicalHS.reference C₀ C₁ * P)) +
      (1+α⁻¹)*(t/((1-c)*eps)) := by
        gcongr
    _ = _ := by ring


end C149.ThresholdJoin
