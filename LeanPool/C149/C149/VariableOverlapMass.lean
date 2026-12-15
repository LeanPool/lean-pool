/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.PhysicalDualSupport
public import LeanPool.C149.C149.BlockProfileJoin

/-!
DRE26 equation (8) with the actual low-space overlap norm, the actual global
input cutoff and its actual inverse-dual support. No projection equality or
strict overlap is assumed.
-/

@[expose] public section



noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace C149.VariableOverlapMass

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- Actual low-subspace overlap, including empty low spaces. Cauchy–Schwarz
and the actual low-column isometries give the inclusive endpoint q=1. -/
theorem actual_low_overlap_bounds
    (A B : Matrix k k ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (eps : ℝ) :
    let U := C149.CrossNorm.lowColumns hA.isHermitian eps
    let V := C149.CrossNorm.lowColumns hB.isHermitian eps
    0 ≤ ‖Uᴴ * V‖ ∧ ‖Uᴴ * V‖ ≤ 1 := by
  intro U V
  refine ⟨norm_nonneg _, ?_⟩
  apply C149.CrossNorm.cross_norm_le_of_unit_overlap U V 1 zero_le_one
  intro x y hx hy
  calc
    ‖inner ℂ (C149.CrossNorm.rectCLM U y) (C149.CrossNorm.rectCLM V x)‖ ≤
        ‖C149.CrossNorm.rectCLM U y‖ * ‖C149.CrossNorm.rectCLM V x‖ := norm_inner_le_norm _ _
    _ = 1 := by
      rw [C149.CrossNorm.rectCLM_isometry_of_gram U
        (C149.CrossNorm.lowColumns_isometry hA.isHermitian eps) y,
        C149.CrossNorm.rectCLM_isometry_of_gram V
        (C149.CrossNorm.lowColumns_isometry hB.isHermitian eps) x, hx, hy]
      norm_num

/-- The norm convention gives exactly zero if either actual low space is
empty, as required by the source definition of q_eps. -/
theorem actual_low_overlap_zero_of_empty
    (A B : Matrix k k ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (eps : ℝ)
    (hEmpty : IsEmpty (C149.CrossNorm.LowIndex hA.isHermitian eps) ∨
      IsEmpty (C149.CrossNorm.LowIndex hB.isHermitian eps)) :
    ‖(C149.CrossNorm.lowColumns hA.isHermitian eps)ᴴ *
      C149.CrossNorm.lowColumns hB.isHermitian eps‖ = 0 := by
  rcases hEmpty with hI | hJ
  · let := hI
    have hz : (C149.CrossNorm.lowColumns hA.isHermitian eps)ᴴ *
        C149.CrossNorm.lowColumns hB.isHermitian eps = 0 := by
      ext i j
      exact isEmptyElim i
    rw [hz, norm_zero]
  · let := hJ
    have hz : (C149.CrossNorm.lowColumns hA.isHermitian eps)ᴴ *
        C149.CrossNorm.lowColumns hB.isHermitian eps = 0 := by
      ext i j
      exact isEmptyElim j
    rw [hz, norm_zero]

/-- Source DRE26 (8), with the actual variable overlap at every real
threshold. The global input spectral cutoff is joined to actual block low
columns by accepted BlockProfileJoin theorems; it is not a supplied identity.
The physical mass inequality is linear in PSD signals, so normalized density
signals are included without imposing an unnecessary extra normalization. -/
theorem actual_variable_overlap_mass_bound
    (A B C₀ C₁ : Matrix k k ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (c eps : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) :
    let U := C149.CrossNorm.lowColumns hA.isHermitian eps
    let V := C149.CrossNorm.lowColumns hB.isHermitian eps
    let q := ‖Uᴴ * V‖
    let Z := C149.PhysicalHS.cqVectors (k := k) c
    let Pin := C149.SpectralGap.lowSpectralProjection
      (C149.PhysicalHS.reference_posSemidef hA hB).isHermitian eps
    0 ≤ q ∧ q ≤ 1 ∧ 0 < 1 - c^2*q^2 ∧
      0 < (1-c^2)/(1-c^2*q^2) ∧ (1-c^2)/(1-c^2*q^2) ≤ 1 ∧
      C003B.BlockGap.rTr
          ((Z * C149.PhysicalHS.reference C₀ C₁ * Zᴴ) *
            C149.SpectralGapConcrete.gramSupportProjection ((Zᴴ)⁻¹ * Pin)) ≤
        ((1-c^2)/(1-c^2*q^2)) *
          C003B.BlockGap.rTr (C149.PhysicalHS.reference C₀ C₁ * Pin) := by
  intro U V q Z Pin
  have hq := actual_low_overlap_bounds A B hA hB eps
  have hq0 : 0 ≤ q := hq.1
  have hq1 : q ≤ 1 := hq.2
  have hq2 : q^2 ≤ 1 := by nlinarith
  have ha : 0 < 1 - c^2 := by nlinarith
  have hprod : c^2 * q^2 ≤ c^2 := mul_le_of_le_one_right (sq_nonneg c) hq2
  have hd : 0 < 1 - c^2*q^2 := by linarith
  have hco0 : 0 < (1-c^2)/(1-c^2*q^2) := div_pos ha hd
  have hco1 : (1-c^2)/(1-c^2*q^2) ≤ 1 := by
    apply (div_le_one hd).mpr
    linarith
  have hOrders := C149.CrossNorm.cross_gram_order_of_norm_le (Uᴴ * V) q hq0 (le_refl _)
  have hPin : C149.ThresholdMass.inputProjection U V = Pin :=
    C149.BlockProfileJoin.actual_input_projection_spectral A B hA hB eps
  have hBridge : C149.SpectralGapConcrete.gramSupportProjection ((Zᴴ)⁻¹ * Pin) =
      C149.ThresholdMass.rangeProjection (C149.DualGram.dualColumns Z U V) := by
    dsimp only [Pin]
    rw [C149.BlockProfileJoin.reference_lowProjection_blocks A B hA hB eps]
    exact C149.PhysicalDualSupport.actual_square_support_eq_dual_low_range A B hA hB c eps hc hc1
  have hMass := C149.ThresholdMass.physical_low_mass_bound c q hc hc1 U V
    (C149.CrossNorm.lowColumns_isometry hA.isHermitian eps)
    (C149.CrossNorm.lowColumns_isometry hB.isHermitian eps)
    C₀ C₁ hC₀ hC₁ hd hOrders.1 hOrders.2
  refine ⟨hq0, hq1, hd, hco0, hco1, ?_⟩
  rw [hBridge]
  simpa only [hPin] using hMass


end C149.VariableOverlapMass
