/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.DRE43Completion

/-! # Ambient trace representation of the full-frame inverse-dual bonus -/

@[expose] public section

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder BigOperators

namespace C149.DRE43AmbientBonus
open C003B.BlockGap

variable {k I J : Type*} [Fintype k] [DecidableEq k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/- The algebraic isometry lift is the central new interface: it turns
frame-coordinate Schur inverses into a basis-free ambient rational operator.
No helper or comparison state enters this lemma. -/
theorem inverse_isometry_lift (F : Matrix k I ℂ) (D : Matrix I I ℂ)
    (hF : Fᴴ * F = 1) (hB : IsUnit ((1 : Matrix I I ℂ) - D)) :
    ((1 : Matrix k k ℂ) - F * D * Fᴴ)⁻¹ =
      1 + F * (((1 : Matrix I I ℂ) - D)⁻¹ - 1) * Fᴴ := by
  let B : Matrix I I ℂ := 1 - D
  let A : Matrix k k ℂ := 1 - F * D * Fᴴ
  let R : Matrix k k ℂ := 1 + F * (B⁻¹ - 1) * Fᴴ
  have hBd := (Matrix.isUnit_iff_isUnit_det B).mp (show IsUnit B from hB)
  have hBB : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hBd
  have hAR : A * R = 1 := by
    have hprod : A * R = 1 + F * (B * B⁻¹ - 1) * Fᴴ := by
      dsimp [A, R, B]
      simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
      simp only [← Matrix.mul_assoc, hF, Matrix.one_mul]
      noncomm_ring
    rw [hprod, hBB]
    simp
  have hdet : A.det * R.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hAR
  have hAd : A.det ≠ 0 := by
    intro hz
    simp [hz] at hdet
  have hAunit : IsUnit A :=
    (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hAd)
  have hAiA : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hAunit)
  have hRA : R = A⁻¹ := by
    calc
      R = (A⁻¹ * A) * R := by rw [hAiA, Matrix.one_mul]
      _ = A⁻¹ := by rw [Matrix.mul_assoc, hAR, Matrix.mul_one]
  simpa only [A, R, B] using hRA.symm

omit [DecidableEq k] in
/-- The full complex overlap of two arbitrary isometric frames is a
contraction in both label coordinates, including empty frame types. -/
theorem overlap_le_one (F : Matrix k I ℂ) (W : Matrix k J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1) :
    (Fᴴ * W) * (Fᴴ * W)ᴴ ≤ (1 : Matrix I I ℂ) ∧
      (Fᴴ * W)ᴴ * (Fᴴ * W) ≤ (1 : Matrix J J ℂ) := by
  classical
  have h₀ := (C149.TwoEigenvalueBonus.frame_complement_posSemidef W hW).conjTranspose_mul_mul_same F
  have h₁ := (C149.TwoEigenvalueBonus.frame_complement_posSemidef F hF).conjTranspose_mul_mul_same W
  constructor
  · apply Matrix.le_iff.mpr
    convert h₀ using 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Matrix.mul_assoc, hF, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
  · apply Matrix.le_iff.mpr
    convert h₁ using 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Matrix.mul_assoc, hW, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]

/-- The ambient product of a frame and its conjugate transpose. -/
def frameProjection (V : Matrix k I ℂ) : Matrix k k ℂ := V * Vᴴ

/-- The ambient operator assembled from both inverse-dual frame terms. -/
def ambientBonusDensity (c : ℝ) (F : Matrix k I ℂ) (W : Matrix k J ℂ) :
    Matrix k k ℂ :=
  let PF := frameProjection F
  let PW := frameProjection W
  let a := 1 - c^2
  a • (((1 : Matrix k k ℂ) - c^2 • (PF * PW * PF))⁻¹ - 1 +
       (((1 : Matrix k k ℂ) - c^2 • (PW * PF * PW))⁻¹ - 1))

theorem inverse_lift_frame (F : Matrix k I ℂ) (W : Matrix k J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) :
    ((1 : Matrix k k ℂ) - c^2 •
      (frameProjection F * frameProjection W * frameProjection F))⁻¹ =
      1 + F * (((1 : Matrix I I ℂ) - c^2 •
        ((Fᴴ * W) * (Fᴴ * W)ᴴ))⁻¹ - 1) * Fᴴ := by
  let S := Fᴴ * W
  have hc2 : c^2 < 1 := by nlinarith
  have hd : 0 < 1-c^2*(1:ℝ)^2 := by nlinarith
  have hb := (overlap_le_one F W hF hW).1
  have hB : (1-c^2 • (S*Sᴴ)).PosDef :=
    (C149.TwoEigenvalueBonus.schur_bounds (S*Sᴴ) c 1
      (Matrix.posSemidef_self_mul_conjTranspose S)
      (by simpa only [one_pow, one_smul] using hb) hd).1
  have h := inverse_isometry_lift F (c^2 • (S*Sᴴ)) hF hB.isUnit
  simpa only [S, frameProjection, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose] using h

omit [DecidableEq k] [DecidableEq I] in
theorem frame_trace_cycle (tau : Matrix k k ℂ) (F : Matrix k I ℂ)
    (B : Matrix I I ℂ) :
    rTr ((Fᴴ * tau * F) * B) = rTr (tau * (F * B * Fᴴ)) := by
  calc
    _ = rTr (Fᴴ * (tau * F * B)) := by simp only [Matrix.mul_assoc]
    _ = rTr ((tau * F * B) * Fᴴ) := rTr_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

omit [DecidableEq k] in
theorem bonusOperator_diagonal (F : Matrix k I ℂ) (W : Matrix k J ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) :
    C149.TwoEigenvalueBonus.bonusOperator c (Fᴴ * W) =
      fromBlocks
        ((1-c^2) • (((1 : Matrix I I ℂ)-c^2 • ((Fᴴ*W)*(Fᴴ*W)ᴴ))⁻¹-1))
        0 0
        ((1-c^2) • (((1 : Matrix J J ℂ)-c^2 • ((Fᴴ*W)ᴴ*(Fᴴ*W)))⁻¹-1)) := by
  let S := Fᴴ * W
  have hc2 : c^2 < 1 := by nlinarith
  have hd : 0 < 1-c^2*(1:ℝ)^2 := by nlinarith
  obtain ⟨hb₀,hb₁⟩ := overlap_le_one F W hF hW
  have hdiag := C149.TwoEigenvalueBonus.dualGram_inverse_diagonals S c 1
    hc2 hd (by simpa only [one_pow,one_smul] using hb₀)
    (by simpa only [one_pow,one_smul] using hb₁)
  let D₀ : Matrix I I ℂ := (1-c^2) • (1-c^2 • (S*Sᴴ))⁻¹ - (1-c^2) • 1
  let D₁ : Matrix J J ℂ := (1-c^2) • (1-c^2 • (Sᴴ*S))⁻¹ - (1-c^2) • 1
  have hD : C149.TwoEigenvalueBonus.bonusOperator c S = fromBlocks D₀ 0 0 D₁ := by
    simp only [C149.TwoEigenvalueBonus.bonusOperator,
      C149.TwoEigenvalueBonus.labelPinch, hdiag.1, hdiag.2]
    ext i j
    cases i <;> cases j <;> simp [D₀, D₁, Matrix.fromBlocks, Matrix.one_apply]
  simpa only [S, D₀, D₁, smul_sub] using hD

/-- The exact full-frame physical inverse-dual bonus is the trace of one
basis-free ambient operator. No comparison commutation is imposed. -/
theorem bonus_eq_ambient (tau : Matrix k k ℂ) (F : Matrix k I ℂ)
    (W : Matrix k J ℂ) (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1)
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) :
    C149.DRE43Completion.bonus tau c F W =
      rTr (tau * ambientBonusDensity c F W) := by
  let S := Fᴴ*W
  let D₀ : Matrix I I ℂ := (1-c^2) • (((1:Matrix I I ℂ)-c^2 • (S*Sᴴ))⁻¹-1)
  let D₁ : Matrix J J ℂ := (1-c^2) • (((1:Matrix J J ℂ)-c^2 • (Sᴴ*S))⁻¹-1)
  have hOp : C149.TwoEigenvalueBonus.bonusOperator c S =
      fromBlocks D₀ 0 0 D₁ := bonusOperator_diagonal F W hF hW c hc hc1
  have hFcycle := frame_trace_cycle tau F D₀
  have hWcycle := frame_trace_cycle tau W D₁
  have hFLift := inverse_lift_frame F W hF hW c hc hc1
  have hWLift := inverse_lift_frame W F hW hF c hc hc1
  rw [C149.DRE43Completion.bonus_trace, hOp]
  simp only [C149.DRE43Completion.weight, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, rTr_fromBlocks]
  rw [hFcycle,hWcycle]
  unfold ambientBonusDensity
  dsimp only
  rw [hFLift]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hWLift
  rw [hWLift]
  rw [← rTr_add, ← Matrix.mul_add]
  apply congrArg (fun X : Matrix k k ℂ => rTr (tau * X))
  dsimp [D₀, D₁, S]
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  module

end C149.DRE43AmbientBonus
