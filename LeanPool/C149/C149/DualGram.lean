/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.OverlapLoss
public import LeanPool.C149.C149.BoundedCongruence
public import LeanPool.C149.C149.CQPullback
public import LeanPool.C149.C003B.BlockGap

/-! Inverse Gram bounds for independently indexed helper blocks. -/

@[expose] public section

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.DualGram

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The two independently indexed helper subspaces embedded in the two
label blocks. `I` and `J` may each be empty. -/
def helperColumns {k : Type*}
    (U : Matrix k I ℂ) (V : Matrix k J ℂ) :
    Matrix (k ⊕ k) (I ⊕ J) ℂ := fromBlocks U 0 0 V

/-- Actual dual output columns under an arbitrary invertible square output map. -/
def dualColumns {k : Type*} [Fintype k] [DecidableEq k]
    (Z : Matrix (k ⊕ k) (k ⊕ k) ℂ)
    (U : Matrix k I ℂ) (V : Matrix k J ℂ) :
    Matrix (k ⊕ k) (I ⊕ J) ℂ :=
  (Zᴴ)⁻¹ * helperColumns U V

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
/-- The correct inverse orientation is `(Zᴴ * Z)⁻¹`, even for a
nonunitary physical square map. -/
theorem dualColumns_gram {k : Type*} [Fintype k] [DecidableEq k]
    (Z : Matrix (k ⊕ k) (k ⊕ k) ℂ)
    (U : Matrix k I ℂ) (V : Matrix k J ℂ) :
    (dualColumns Z U V)ᴴ * dualColumns Z U V =
      (helperColumns U V)ᴴ * (Zᴴ * Z)⁻¹ * helperColumns U V := by
  simp only [dualColumns, conjTranspose_mul, conjTranspose_nonsing_inv,
    conjTranspose_conjTranspose, Matrix.mul_inv_rev, Matrix.mul_assoc]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
/-- Dual compression cancels the physical congruence and leaves exactly the
two signal blocks. No commutation of signal and overlap is assumed. -/
theorem dualColumns_compression {k : Type*} [Fintype k] [DecidableEq k]
    (Z : Matrix (k ⊕ k) (k ⊕ k) ℂ) (hZ : IsUnit Z)
    (U : Matrix k I ℂ) (V : Matrix k J ℂ)
    (C₀ C₁ : Matrix k k ℂ) :
    (dualColumns Z U V)ᴴ *
        (Z * C149.PhysicalHS.reference C₀ C₁ * Zᴴ) *
        dualColumns Z U V =
      fromBlocks (Uᴴ * C₀ * U) 0 0 (Vᴴ * C₁ * V) := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hZ
  have hhd := (Matrix.isUnit_iff_isUnit_det _).mp
    ((Matrix.isUnit_conjTranspose Z).mpr hZ)
  simp only [dualColumns, helperColumns, conjTranspose_mul, conjTranspose_nonsing_inv,
    conjTranspose_conjTranspose, mul_assoc]
  calc
    _ = (fromBlocks U 0 0 V)ᴴ *
        ((Z⁻¹ * Z) * C149.PhysicalHS.reference C₀ C₁ *
          (Zᴴ * (Zᴴ)⁻¹)) * fromBlocks U 0 0 V := by
          simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [Matrix.nonsing_inv_mul _ hd, Matrix.mul_nonsing_inv _ hhd]
      simp [C149.PhysicalHS.reference, fromBlocks_conjTranspose,
        fromBlocks_multiply]

/-- The rectangular dual Gram with the scalar `a` omitted. Its off-diagonal
block is the actual overlap matrix between two independently indexed subspaces. -/
def core (c : ℝ) (Q : Matrix I J ℂ) : Matrix (I ⊕ J) (I ⊕ J) ℂ :=
  fromBlocks 1 (-(c • Q)) (-(c • Qᴴ)) 1

/-- Lower inverse diagonal for a generic rectangular Hermitian block matrix. -/
theorem block_inverse_lower {D : Matrix I I ℂ} {E : Matrix J J ℂ}
    (hD : IsUnit D) (Y : Matrix I J ℂ)
    (hS : IsUnit (E - Yᴴ * D⁻¹ * Y)) :
    ((fromBlocks D Y Yᴴ E)⁻¹).toBlocks₂₂ = (E - Yᴴ * D⁻¹ * Y)⁻¹ := by
  let := hD.invertible
  have hs : IsUnit (E - Yᴴ * ⅟D * Y) := by
    simpa only [invOf_eq_nonsing_inv] using hS
  let := hs.invertible
  let := Matrix.fromBlocks₁₁Invertible D Y Yᴴ E
  have hi := Matrix.invOf_fromBlocks₁₁_eq D Y Yᴴ E
  simpa only [invOf_eq_nonsing_inv, toBlocks_fromBlocks₂₂] using
    congrArg Matrix.toBlocks₂₂ hi

/-- Exact upper inverse diagonal. The premise is the actual Schur
invertibility; no square-overlap or nonempty-index hypothesis is used. -/
theorem core_inverse_upper (c : ℝ) (Q : Matrix I J ℂ)
    (hS : IsUnit ((1 : Matrix I I ℂ) - c ^ 2 • (Q * Qᴴ))) :
    ((core c Q)⁻¹).toBlocks₁₁ = ((1 : Matrix I I ℂ) - c ^ 2 • (Q * Qᴴ))⁻¹ := by
  have hY : (-(c • Q))ᴴ = -(c • Qᴴ) := by simp
  have hcalc : (1 : Matrix I I ℂ) - (-(c • Q)) * (1 : Matrix J J ℂ)⁻¹ * (-(c • Q))ᴴ =
      1 - c ^ 2 • (Q * Qᴴ) := by
    simp [hY, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]
  have h := C149.OverlapLoss.block_inverse_diagonal (D := (1 : Matrix I I ℂ))
      (E := (1 : Matrix J J ℂ)) isUnit_one (-(c • Q)) (hcalc.symm ▸ hS)
  rw [hcalc] at h
  simpa only [core, hY] using h

omit [Fintype I] [Fintype J] in
/-- The exact dual Gram under the accepted physical pure-pair map. -/
theorem cq_dualColumns_gram {k : Type*} [Fintype k] [DecidableEq k]
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (U : Matrix k I ℂ) (V : Matrix k J ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (dualColumns (C149.PhysicalHS.cqVectors c) U V)ᴴ *
      dualColumns (C149.PhysicalHS.cqVectors c) U V =
        (1 - c ^ 2)⁻¹ • core c (Uᴴ * V) := by
  have hc2 : c ^ 2 < 1 := by nlinarith
  rw [dualColumns_gram, C149.PhysicalHS.cqVectors_gram hc hc1,
    C149.PhysicalHS.cqGram_inverse hc2]
  have hblock : (1 : Matrix (k ⊕ k) (k ⊕ k) ℂ) - c • C149.PhysicalHS.flip =
      fromBlocks 1 (-(c • (1 : Matrix k k ℂ))) (-(c • (1 : Matrix k k ℂ))) 1 := by
    ext i j
    cases i <;> cases j <;>
      simp [C149.PhysicalHS.flip, Matrix.one_apply]
  rw [hblock]
  simp [helperColumns, core, fromBlocks_conjTranspose,
    fromBlocks_multiply, Matrix.mul_smul, Matrix.smul_mul, hU, hV]

/-- Exact lower inverse diagonal with a separate `J`-indexed Schur operator. -/
theorem core_inverse_lower (c : ℝ) (Q : Matrix I J ℂ)
    (hS : IsUnit ((1 : Matrix J J ℂ) - c ^ 2 • (Qᴴ * Q))) :
    ((core c Q)⁻¹).toBlocks₂₂ = ((1 : Matrix J J ℂ) - c ^ 2 • (Qᴴ * Q))⁻¹ := by
  have hY : (-(c • Q))ᴴ = -(c • Qᴴ) := by simp
  have hcalc : (1 : Matrix J J ℂ) - (-(c • Q))ᴴ * (1 : Matrix I I ℂ)⁻¹ * (-(c • Q)) =
      1 - c ^ 2 • (Qᴴ * Q) := by
    simp [hY, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]
  have h := block_inverse_lower (D := (1 : Matrix I I ℂ))
      (E := (1 : Matrix J J ℂ)) isUnit_one (-(c • Q)) (hcalc.symm ▸ hS)
  rw [hcalc] at h
  simpa only [core, hY] using h

/-- The compressed signal trace sees only the two inverse-Gram diagonal
blocks, even when either positive signal block fails to commute with Q. -/
theorem block_diagonal_trace (c : ℝ) (Q : Matrix I J ℂ)
    (C₀ : Matrix I I ℂ) (C₁ : Matrix J J ℂ) :
    C003B.BlockGap.rTr
        (fromBlocks C₀ 0 0 C₁ * (core c Q)⁻¹) =
      C003B.BlockGap.rTr (C₀ * ((core c Q)⁻¹).toBlocks₁₁) +
      C003B.BlockGap.rTr (C₁ * ((core c Q)⁻¹).toBlocks₂₂) := by
  calc
    _ = C003B.BlockGap.rTr
        (fromBlocks C₀ 0 0 C₁ *
          fromBlocks ((core c Q)⁻¹).toBlocks₁₁ ((core c Q)⁻¹).toBlocks₁₂
            ((core c Q)⁻¹).toBlocks₂₁ ((core c Q)⁻¹).toBlocks₂₂) := by
          rw [fromBlocks_toBlocks]
    _ = _ := by
      simp [fromBlocks_multiply, C003B.BlockGap.rTr_fromBlocks]

/-- Weighted trace monotonicity for one PSD signal block; no commutation. -/
theorem weighted_trace_upper {n : Type*} [Fintype n] [DecidableEq n]
    (C G : Matrix n n ℂ) (hC : C.PosSemidef) (b : ℝ)
    (hG : G ≤ b • (1 : Matrix n n ℂ)) :
    C003B.BlockGap.rTr (C * G) ≤ b * C003B.BlockGap.rTr C := by
  have h := C003B.BlockGap.rTr_mul_nonneg hC (Matrix.le_iff.mp hG)
  rw [mul_sub, C003B.BlockGap.rTr_sub] at h
  have hb : C * (b • (1 : Matrix n n ℂ)) = b • C := by simp
  rw [hb, C003B.BlockGap.rTr_smul] at h
  linarith

/-- The source's block-diagonal compression step, conditional on the two
inverse-Gram diagonal bounds. Neither signal block commutes with the overlap. -/
theorem core_signal_trace_upper (c : ℝ) (Q : Matrix I J ℂ)
    (C₀ : Matrix I I ℂ) (C₁ : Matrix J J ℂ)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef) (b : ℝ)
    (h₀ : ((core c Q)⁻¹).toBlocks₁₁ ≤ b • (1 : Matrix I I ℂ))
    (h₁ : ((core c Q)⁻¹).toBlocks₂₂ ≤ b • (1 : Matrix J J ℂ)) :
    C003B.BlockGap.rTr (fromBlocks C₀ 0 0 C₁ * (core c Q)⁻¹) ≤
      b * C003B.BlockGap.rTr (fromBlocks C₀ 0 0 C₁) := by
  rw [block_diagonal_trace, C003B.BlockGap.rTr_fromBlocks]
  have hu := weighted_trace_upper C₀ ((core c Q)⁻¹).toBlocks₁₁ hC₀ b h₀
  have hl := weighted_trace_upper C₁ ((core c Q)⁻¹).toBlocks₂₂ hC₁ b h₁
  linarith

/-- Lower Schur order gives a unit and an inverse bound. -/
theorem schur_lower_inverse_bound {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℂ) (d : ℝ) (hd : 0 < d)
    (hlo : d • (1 : Matrix n n ℂ) ≤ S) :
    IsUnit S ∧ S⁻¹ ≤ d⁻¹ • (1 : Matrix n n ℂ) := by
  have hp : S.PosDef := by
    have hdiff : (S - d • (1 : Matrix n n ℂ)).PosSemidef := Matrix.le_iff.mp hlo
    have h := (Matrix.PosDef.one.smul hd).add_posSemidef hdiff
    convert h using 1; abel
  constructor
  · exact hp.isUnit
  · simpa only [C149.PhysicalHS.inv_real_smul isUnit_one hd.ne', inv_one] using
      C149.PhysicalHS.inverse_order (Matrix.PosDef.one.smul hd) hlo

/-- Rectangular dual-Gram inverse diagonals obey the sharp common Schur
lower bound. The premise can be discharged later from the actual angle q. -/
theorem core_inverse_diagonals_le (c d : ℝ) (Q : Matrix I J ℂ)
    (hd : 0 < d)
    (h₀ : d • (1 : Matrix I I ℂ) ≤ 1 - c ^ 2 • (Q * Qᴴ))
    (h₁ : d • (1 : Matrix J J ℂ) ≤ 1 - c ^ 2 • (Qᴴ * Q)) :
    ((core c Q)⁻¹).toBlocks₁₁ ≤ d⁻¹ • (1 : Matrix I I ℂ) ∧
    ((core c Q)⁻¹).toBlocks₂₂ ≤ d⁻¹ • (1 : Matrix J J ℂ) := by
  obtain ⟨hu, hb₀⟩ := schur_lower_inverse_bound _ d hd h₀
  obtain ⟨hl, hb₁⟩ := schur_lower_inverse_bound _ d hd h₁
  exact ⟨(core_inverse_upper c Q hu).symm ▸ hb₀,
    (core_inverse_lower c Q hl).symm ▸ hb₁⟩

/-- Conditional sharp mass coefficient for the unscaled rectangular core. -/
theorem core_signal_trace_le_of_schur_lower (c d : ℝ) (Q : Matrix I J ℂ)
    (C₀ : Matrix I I ℂ) (C₁ : Matrix J J ℂ)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (hd : 0 < d)
    (h₀ : d • (1 : Matrix I I ℂ) ≤ 1 - c ^ 2 • (Q * Qᴴ))
    (h₁ : d • (1 : Matrix J J ℂ) ≤ 1 - c ^ 2 • (Qᴴ * Q)) :
    C003B.BlockGap.rTr (fromBlocks C₀ 0 0 C₁ * (core c Q)⁻¹) ≤
      d⁻¹ * C003B.BlockGap.rTr (fromBlocks C₀ 0 0 C₁) := by
  obtain ⟨hu, hl⟩ := core_inverse_diagonals_le c d Q hd h₀ h₁
  exact core_signal_trace_upper c Q C₀ C₁ hC₀ hC₁ d⁻¹ hu hl

/-- Sharp rectangular overlap coefficient, with the two actual operator-norm
square bounds supplied as Loewner hypotheses. The Euclidean norm bridge is a
separate obligation at the spectral-subspace interface. -/
theorem core_signal_trace_le_of_overlap_order (c q : ℝ) (Q : Matrix I J ℂ)
    (C₀ : Matrix I I ℂ) (C₁ : Matrix J J ℂ)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (hd : 0 < 1 - c ^ 2 * q ^ 2)
    (hq₀ : Q * Qᴴ ≤ q ^ 2 • (1 : Matrix I I ℂ))
    (hq₁ : Qᴴ * Q ≤ q ^ 2 • (1 : Matrix J J ℂ)) :
    C003B.BlockGap.rTr (fromBlocks C₀ 0 0 C₁ * (core c Q)⁻¹) ≤
      (1 - c ^ 2 * q ^ 2)⁻¹ * C003B.BlockGap.rTr (fromBlocks C₀ 0 0 C₁) := by
  have h₀ : (1 - c ^ 2 * q ^ 2) • (1 : Matrix I I ℂ) ≤ 1 - c ^ 2 • (Q * Qᴴ) := by
    apply Matrix.le_iff.mpr
    have h := (Matrix.le_iff.mp hq₀).smul (sq_nonneg c)
    convert h using 1; module
  have h₁ : (1 - c ^ 2 * q ^ 2) • (1 : Matrix J J ℂ) ≤ 1 - c ^ 2 • (Qᴴ * Q) := by
    apply Matrix.le_iff.mpr
    have h := (Matrix.le_iff.mp hq₁).smul (sq_nonneg c)
    convert h using 1; module
  exact core_signal_trace_le_of_schur_lower c (1 - c ^ 2 * q ^ 2) Q C₀ C₁
    hC₀ hC₁ hd h₀ h₁


end C149.DualGram
