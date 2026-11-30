/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.ThresholdMass
public import LeanPool.C149.C149.CrossNorm

/-! # Threshold floors for low spectral projections

Identify the block projection and apply its spectral floor to the finite mass bound.
-/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace C149.ThresholdFloor

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- The block-diagonal input range projection has the two actual single-block
low spectral projections as its diagonal blocks, even when either low set is
empty. -/
theorem actual_input_projection_blocks
    (A B : Matrix k k ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (eps : ℝ) :
    C149.ThresholdMass.inputProjection
      (C149.CrossNorm.lowColumns hA.isHermitian eps)
      (C149.CrossNorm.lowColumns hB.isHermitian eps) =
    C149.PhysicalHS.reference
      (C149.SpectralGap.lowSpectralProjection hA.isHermitian eps)
      (C149.SpectralGap.lowSpectralProjection hB.isHermitian eps) := by
  let U := C149.CrossNorm.lowColumns hA.isHermitian eps
  let V := C149.CrossNorm.lowColumns hB.isHermitian eps
  have hUA : U * Uᴴ =
      C149.SpectralGap.lowSpectralProjection hA.isHermitian eps := by
    simpa only [C149.SpectralGap.lowSpectralProjection,
      C149.LowSpectrumAngle.lowEigenSet] using
      C149.CrossNorm.lowColumns_range_projection hA.isHermitian eps
  have hVB : V * Vᴴ =
      C149.SpectralGap.lowSpectralProjection hB.isHermitian eps := by
    simpa only [C149.SpectralGap.lowSpectralProjection,
      C149.LowSpectrumAngle.lowEigenSet] using
      C149.CrossNorm.lowColumns_range_projection hB.isHermitian eps
  dsimp only [U] at hUA
  dsimp only [V] at hVB
  simp [C149.ThresholdMass.inputProjection, C149.DualGram.helperColumns,
    C149.PhysicalHS.reference, fromBlocks_conjTranspose,
    fromBlocks_multiply, hUA, hVB]

/-- Actual low-eigenvector block columns satisfy the spectral floor needed for
the finite output gap theorem; no full block-eigenbasis identification is needed. -/
theorem actual_input_projection_floor
    (A B : Matrix k k ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (eps : ℝ) :
    eps • (1 - C149.ThresholdMass.inputProjection
      (C149.CrossNorm.lowColumns hA.isHermitian eps)
      (C149.CrossNorm.lowColumns hB.isHermitian eps)) ≤
        C149.PhysicalHS.reference A B := by
  rw [actual_input_projection_blocks A B hA hB eps]
  have hA' := C149.SpectralGap.lowSpectralProjection_floor hA eps
  have hB' := C149.SpectralGap.lowSpectralProjection_floor hB eps
  have hshape : eps • (1 - C149.PhysicalHS.reference
      (C149.SpectralGap.lowSpectralProjection hA.isHermitian eps)
      (C149.SpectralGap.lowSpectralProjection hB.isHermitian eps)) =
      C149.PhysicalHS.reference
        (eps • (1 - C149.SpectralGap.lowSpectralProjection hA.isHermitian eps))
        (eps • (1 - C149.SpectralGap.lowSpectralProjection hB.isHermitian eps)) := by
    ext i j
    cases i <;> cases j <;> simp [C149.PhysicalHS.reference, Matrix.one_apply]
  rw [hshape]
  exact C149.PhysicalHS.reference_order hA' hB'

/-- Source-specific equation (3.2): actual low eigenvector columns, rectangular
overlap, and the DRE24 angle coefficient derived from the reference-sum
spectral bounds. Both low sets may be empty. -/
theorem actual_low_mass_bound [Nonempty k]
    (c m M eps : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (hm : 0 < m) (hmM : m ≤ M) (heps : 0 ≤ eps) (hepsm : eps < m / 2)
    (A B C₀ C₁ : Matrix k k ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (hlo : (m : ℂ) • (1 : Matrix k k ℂ) ≤ A + B)
    (hhi : A + B ≤ (M : ℂ) • (1 : Matrix k k ℂ)) :
    let U := C149.CrossNorm.lowColumns hA.isHermitian eps
    let V := C149.CrossNorm.lowColumns hB.isHermitian eps
    let q := (M - m) / (M + m) + 4 * eps / (M + m)
    let Z := C149.PhysicalHS.cqVectors (k:=k) c
    C003B.BlockGap.rTr
      ((Z * C149.PhysicalHS.reference C₀ C₁ * Zᴴ) *
        C149.ThresholdMass.rangeProjection (C149.DualGram.dualColumns Z U V)) ≤
      ((1-c^2)/(1-c^2*q^2)) *
        C003B.BlockGap.rTr
          (C149.PhysicalHS.reference C₀ C₁ * C149.ThresholdMass.inputProjection U V) := by
  intro U V q Z
  have horders := C149.CrossNorm.low_cross_gram_order A B hA hB
    m M eps hm hmM heps hlo hhi
  have hd := C149.CrossNorm.low_cross_denominator_pos c m M eps
    hc hc1 hm hmM heps hepsm
  exact C149.ThresholdMass.physical_low_mass_bound c q hc.le hc1 U V
    (C149.CrossNorm.lowColumns_isometry hA.isHermitian eps)
    (C149.CrossNorm.lowColumns_isometry hB.isHermitian eps)
    C₀ C₁ hC₀ hC₁ hd horders.1 horders.2


end C149.ThresholdFloor
