/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.SpectralGapConcrete
public import LeanPool.C149.C149.BoundedCongruence
public import LeanPool.C149.C149.FixedHelperWhitening

/-! # CQ spectral gap

The literal CQ column Gram bound controls the inverse-adjoint norm and the
low-spectral leakage relative to the dual threshold projection.
-/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace C149.SpectralGapCQ

/-- Exact lower singular-value bound for the accepted CQ column matrix. -/
theorem cqGram_lower
    {k : Type*} [Finite k] [DecidableEq k]
    {c : ℝ} (hc0 : 0 ≤ c) :
    (1-c) • (1 : Matrix (C149.PhysicalHS.Q k) (C149.PhysicalHS.Q k) ℂ) ≤
      C149.PhysicalHS.cqGram c := by
  have hp := (C149.PhysicalHS.one_add_flip_posSemidef (k := k)).smul hc0
  apply Matrix.le_iff.mpr
  convert hp using 1
  simp only [C149.PhysicalHS.cqGram, smul_add, sub_smul, one_smul]
  module_nf

/-- A square invertible matrix's inverse adjoint is a literal left inverse
of the adjoint, without a new inverse assumption. -/
theorem inverseAdjoint_mul
    {n : Type*} [Fintype n] [DecidableEq n]
    {Z : Matrix n n ℂ} (hZ : IsUnit Z) :
    (Zᴴ)⁻¹ * Zᴴ = 1 := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp
    ((Matrix.isUnit_conjTranspose Z).mpr hZ)
  exact Matrix.nonsing_inv_mul _ hd

/-- The inverse-adjoint operator norm bound comes from the genuine Gram
lower bound. -/
theorem inverseAdjoint_norm_sq_le
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {Z : Matrix n n ℂ} (hZ : IsUnit Z)
    {m : ℝ} (hm : 0 < m)
    (hlo : m • (1 : Matrix n n ℂ) ≤ Zᴴ * Z) :
    ‖(Zᴴ)⁻¹‖ ^ 2 ≤ m⁻¹ := by
  have hInv : (Zᴴ*Z)⁻¹ ≤ m⁻¹ • (1 : Matrix n n ℂ) := by
    simpa only [C149.PhysicalHS.inv_real_smul isUnit_one hm.ne', inv_one] using
      C149.PhysicalHS.inverse_order (Matrix.PosDef.one.smul hm) hlo
  have hGram : (Zᴴ*Z).PosDef := by
    simpa only [mul_one, star_eq_conjTranspose] using
      hZ.posDef_star_left_conjugate_iff.mpr
        (Matrix.PosDef.one : (1 : Matrix n n ℂ).PosDef)
  have hNorm := CStarAlgebra.norm_le_norm_of_le_of_nonneg hInv hGram.inv.posSemidef.nonneg
  have hDGram : ((Zᴴ)⁻¹)ᴴ * (Zᴴ)⁻¹ = (Zᴴ*Z)⁻¹ := by
    rw [conjTranspose_nonsing_inv, conjTranspose_conjTranspose, Matrix.mul_inv_rev]
  rw [← hDGram, Matrix.l2_opNorm_conjTranspose_mul_self] at hNorm
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm), norm_one,
    mul_one, pow_two] using hNorm

theorem cqVectors_inverseAdjoint_norm_sq_le
    {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ‖((C149.PhysicalHS.cqVectors (k:=k) c)ᴴ)⁻¹‖ ^ 2 ≤ (1-c)⁻¹ := by
  let Z := C149.PhysicalHS.cqVectors (k:=k) c
  have hZ := C149.PhysicalHS.cqVectors_isUnit (k:=k) hc0 hc1
  have hlow : (1-c) • (1 : Matrix (C149.PhysicalHS.Q k) (C149.PhysicalHS.Q k) ℂ) ≤
      Zᴴ*Z := by
    rw [C149.PhysicalHS.cqVectors_gram hc0 hc1]
    exact cqGram_lower hc0
  exact inverseAdjoint_norm_sq_le hZ (sub_pos.mpr hc1) hlow

/-- The source's dual low-threshold space is represented by the orthogonal
support projector of the inverse-dual low-input columns.  This definition is
valid even when the low spectral cutoff is empty. -/
def cqDualThresholdProjection
    {k : Type*} [Fintype k] [DecidableEq k]
    {S : Matrix (C149.PhysicalHS.Q k) (C149.PhysicalHS.Q k) ℂ}
    (hS : S.PosSemidef) (c eps : ℝ) :
    Matrix (C149.PhysicalHS.Q k) (C149.PhysicalHS.Q k) ℂ :=
  C149.SpectralGapConcrete.gramSupportProjection
    (((C149.PhysicalHS.cqVectors (k:=k) c)ᴴ)⁻¹ *
      C149.SpectralGap.lowSpectralProjection hS.isHermitian eps)

/-- DRE24 equation (4.1) for the accepted literal CQ output matrix, with
actual input/output spectral projections and the exact dual-threshold
orthogonal support projector. -/
theorem cq_actual_spectral_gap
    {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]
    {S : Matrix (C149.PhysicalHS.Q k) (C149.PhysicalHS.Q k) ℂ}
    (hS : S.PosSemidef)
    {c eps t : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (heps : 0 < eps) (ht : 0 ≤ t) :
    ‖(1 - cqDualThresholdProjection hS c eps) *
      C149.SpectralGap.lowSpectralProjection
        (hS.mul_mul_conjTranspose_same (C149.PhysicalHS.cqVectors c)).isHermitian t‖ ^ 2 ≤
      t / ((1-c)*eps) := by
  let Z := C149.PhysicalHS.cqVectors (k:=k) c
  let D := (Zᴴ)⁻¹
  let P := C149.SpectralGap.lowSpectralProjection hS.isHermitian eps
  let W := C149.SpectralGapConcrete.gramSupportProjection (D*P)
  have hWrange : (1-W)*D*P=0 := by
    simpa only [Matrix.mul_assoc] using
      (C149.SpectralGapConcrete.gramSupportProjection_range (D*P))
  have hZ : IsUnit Z := C149.PhysicalHS.cqVectors_isUnit hc0 hc1
  have hDinv : D*Zᴴ=1 := inverseAdjoint_mul hZ
  have hDnorm : ‖D‖^2 ≤ (1-c)⁻¹ :=
    cqVectors_inverseAdjoint_norm_sq_le hc0 hc1
  exact C149.SpectralGap.actual_spectral_gap_c hS
    (C149.SpectralGapConcrete.gramSupportProjection_hermitian (D*P))
    (C149.SpectralGapConcrete.gramSupportProjection_idempotent (D*P))
    heps hc0 hc1 ht hDinv hWrange hDnorm

/-- The same estimate on DRE24's literal `A ⊕ B` reference.  The blocks
may be singular and need not commute. -/
theorem cq_block_reference_spectral_gap
    {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]
    {A B : Matrix k k ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {c eps t : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (heps : 0 < eps) (ht : 0 ≤ t) :
    let S := C149.PhysicalHS.reference A B
    let hS : S.PosSemidef := C149.PhysicalHS.reference_posSemidef hA hB
    ‖(1 - cqDualThresholdProjection hS c eps) *
      C149.SpectralGap.lowSpectralProjection
        (hS.mul_mul_conjTranspose_same (C149.PhysicalHS.cqVectors c)).isHermitian t‖ ^ 2 ≤
      t / ((1-c)*eps) := by
  intro _S hS
  exact cq_actual_spectral_gap hS hc0 hc1 heps ht


end C149.SpectralGapCQ
