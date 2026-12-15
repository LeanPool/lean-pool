/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.VariableOverlapMass

/-!
Actual source DRE26 low-angle (9) joined to the physical low-mass estimate,
with the actual global full cutoff. No projection equality is assumed.
-/

@[expose] public section



noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace C149.LowAngleMass

variable {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]

theorem actual_low_angle_mass_bound
    (A B C₀ C₁ : Matrix k k ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (c m M eps : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (hm : 0 < m) (hmM : m ≤ M) (heps : 0 ≤ eps) (hepsm : eps < m / 2)
    (hlo : (m : ℂ) • (1 : Matrix k k ℂ) ≤ A + B)
    (hhi : A + B ≤ (M : ℂ) • (1 : Matrix k k ℂ)) :
    let U := C149.CrossNorm.lowColumns hA.isHermitian eps
    let V := C149.CrossNorm.lowColumns hB.isHermitian eps
    let q := ‖Uᴴ * V‖
    let qbar := (M-m)/(M+m) + 4*eps/(M+m)
    let Z := C149.PhysicalHS.cqVectors (k := k) c
    let Pin := C149.SpectralGap.lowSpectralProjection
      (C149.PhysicalHS.reference_posSemidef hA hB).isHermitian eps
    0 ≤ q ∧ q ≤ qbar ∧ qbar < 1 ∧ 0 < 1-c^2*qbar^2 ∧
      C003B.BlockGap.rTr
          ((Z * C149.PhysicalHS.reference C₀ C₁ * Zᴴ) *
            C149.SpectralGapConcrete.gramSupportProjection ((Zᴴ)⁻¹ * Pin)) ≤
        ((1-c^2)/(1-c^2*qbar^2)) *
          C003B.BlockGap.rTr (C149.PhysicalHS.reference C₀ C₁ * Pin) := by
  intro U V q qbar Z Pin
  have hq0 : 0 ≤ q := norm_nonneg _
  have hq : q ≤ qbar := C149.CrossNorm.low_cross_norm_le A B hA hB m M eps
    hm hmM heps hlo hhi
  have hqbar : qbar < 1 := C149.ApproxAngle.approximate_angle_lt_one m M eps hm hmM heps hepsm
  have hd : 0 < 1-c^2*qbar^2 := C149.CrossNorm.low_cross_denominator_pos c m M eps
    hc hc1 hm hmM heps hepsm
  have hPin : C149.ThresholdMass.inputProjection U V = Pin :=
    C149.BlockProfileJoin.actual_input_projection_spectral A B hA hB eps
  have hBridge : C149.SpectralGapConcrete.gramSupportProjection ((Zᴴ)⁻¹ * Pin) =
      C149.ThresholdMass.rangeProjection (C149.DualGram.dualColumns Z U V) := by
    dsimp only [Pin]
    rw [C149.BlockProfileJoin.reference_lowProjection_blocks A B hA hB eps]
    exact C149.PhysicalDualSupport.actual_square_support_eq_dual_low_range A B hA hB c eps hc.le hc1
  have hMass := C149.ThresholdFloor.actual_low_mass_bound c m M eps hc hc1 hm hmM heps hepsm
    A B C₀ C₁ hA hB hC₀ hC₁ hlo hhi
  change C003B.BlockGap.rTr
      ((Z * C149.PhysicalHS.reference C₀ C₁ * Zᴴ) *
        C149.ThresholdMass.rangeProjection (C149.DualGram.dualColumns Z U V)) ≤
    ((1-c^2)/(1-c^2*qbar^2)) * C003B.BlockGap.rTr
      (C149.PhysicalHS.reference C₀ C₁ * C149.ThresholdMass.inputProjection U V) at hMass
  refine ⟨hq0, hq, hqbar, hd, ?_⟩
  rw [hBridge]
  rw [hPin] at hMass
  exact hMass


end C149.LowAngleMass
