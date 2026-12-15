/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C003B.BlockGap
public import LeanPool.C149.C003B.PositiveTrace
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Tactic

/-! Projection order bounds and their weighted-trace consequences. -/

@[expose] public section

noncomputable section
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Matrix

namespace C149.ProjectionOrder

/-- Matrix Young inequality for the quadratic form of a sum, with complex cross terms. -/
theorem young_star_mul (n : Type*) [Fintype n]
    (A B : Matrix n n ℂ) (α : ℝ) (hα : 0 < α) :
    (A+B)ᴴ * (A+B) ≤
      (1+α) • (Aᴴ*A) + (1+α⁻¹) • (Bᴴ*B) := by
  have hX : (((α • A-B)ᴴ * (α • A-B)) : Matrix n n ℂ).PosSemidef :=
    posSemidef_conjTranspose_mul_self _
  have hp : (α⁻¹ • ((α • A-B)ᴴ * (α • A-B))).PosSemidef :=
    hX.smul (inv_nonneg.mpr hα.le)
  change ((1+α) • (Aᴴ*A) + (1+α⁻¹) • (Bᴴ*B) -
      (A+B)ᴴ*(A+B)).PosSemidef
  convert hp using 1
  have hia : α⁻¹*α=1 := inv_mul_cancel₀ (ne_of_gt hα)
  have hai : α*α⁻¹=1 := mul_inv_cancel₀ (ne_of_gt hα)
  have hαalg : α^2*α⁻¹=α := by
    calc
      α^2*α⁻¹ = α*(α*α⁻¹) := by ring
      _ = α := by rw [hai]; ring
  simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_smul,
    star_trivial, add_mul, sub_mul, mul_add, mul_sub,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  module_nf
  simp only [hai, hαalg, neg_one_smul]

/-- Exact finite-dimensional projection order bound (DRE24 equation 4.2).
The norm is the Euclidean operator norm, not an entrywise matrix norm. -/
theorem projection_order_of_gap
    {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℂ}
    (hP : P.IsHermitian) (hP2 : P * P = P)
    (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q)
    {ζ α : ℝ} (_hζ : 0 ≤ ζ) (hα : 0 < α)
    (hgap : ‖(1 - Q) * P‖ ^ 2 ≤ ζ) :
    P ≤ (1+α) • Q + ((1+α⁻¹)*ζ) • (1 : Matrix n n ℂ) := by
  let A : Matrix n n ℂ := P*Q
  let B : Matrix n n ℂ := P*(1-Q)
  have hA : Aᴴ*A ≤ Q := by
    have hp := (C003B.BlockGap.complement_projection_posSemidef hP hP2).conjTranspose_mul_mul_same Q
    change (Qᴴ*(1-P)*Q).PosSemidef at hp
    have he : Qᴴ*(1-P)*Q = Q-Aᴴ*A := by
      dsimp [A]
      simp only [hQ.eq, hP.eq, conjTranspose_mul]
      calc
        Q * (1-P) * Q = Q - Q*P*Q := by noncomm_ring [hQ2]
        _ = Q - Q*P*(P*Q) := by
          rw [Matrix.mul_assoc Q P (P*Q), ← Matrix.mul_assoc P P Q, hP2]
          rw [Matrix.mul_assoc Q P Q]
    rw [he] at hp
    exact Matrix.le_iff.mpr hp
  have hBadj : Bᴴ = (1-Q)*P := by
    dsimp [B]
    simp [conjTranspose_mul, hP.eq, hQ.eq]
  have hBN : ‖B‖ = ‖(1-Q)*P‖ := by
    rw [← hBadj]
    exact (Matrix.l2_opNorm_conjTranspose B).symm
  have hBleNorm : Bᴴ*B ≤ (‖B‖^2) • (1 : Matrix n n ℂ) := by
    simpa only [star_eq_conjTranspose, Algebra.algebraMap_eq_smul_one] using
      CStarAlgebra.star_mul_le_algebraMap_norm_sq B
  have hNormLe : (‖B‖^2) • (1 : Matrix n n ℂ) ≤ ζ • 1 := by
    change (ζ • (1 : Matrix n n ℂ) - (‖B‖^2) • 1).PosSemidef
    have hgapB : ‖B‖^2 ≤ ζ := by simpa only [hBN] using hgap
    simpa only [← sub_smul] using
      (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hgapB))
  have hB : Bᴴ*B ≤ ζ • (1 : Matrix n n ℂ) := hBleNorm.trans hNormLe
  have hsum : A+B=P := by
    dsimp [A,B]
    noncomm_ring
  have hquad : Pᴴ*P=P := by rw [hP.eq, hP2]
  calc
    P = (A+B)ᴴ*(A+B) := by rw [hsum, hquad]
    _ ≤ (1+α) • (Aᴴ*A)+(1+α⁻¹) • (Bᴴ*B) :=
      young_star_mul n A B α hα
    _ ≤ (1+α) • Q+(1+α⁻¹) • (ζ • (1 : Matrix n n ℂ)) := by
      exact add_le_add (smul_le_smul_of_nonneg_left hA (by linarith))
        (smul_le_smul_of_nonneg_left hB (by positivity))
    _ = (1+α) • Q+((1+α⁻¹)*ζ) • (1 : Matrix n n ℂ) := by rw [smul_smul]

/-- The normalized PSD weighted-trace consequence of projection order. -/
theorem projection_trace_of_gap
    {n : Type*} [Fintype n] [DecidableEq n]
    {P Q R : Matrix n n ℂ}
    (hP : P.IsHermitian) (hP2 : P * P = P)
    (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q)
    (hR : R.PosSemidef)
    (hTr : C003B.PositiveTrace.rTr R = 1)
    {ζ α : ℝ} (hζ : 0 ≤ ζ) (hα : 0 < α)
    (hgap : ‖(1 - Q) * P‖ ^ 2 ≤ ζ) :
    C003B.PositiveTrace.rTr (R*P) ≤
      (1+α)*C003B.PositiveTrace.rTr (R*Q) + (1+α⁻¹)*ζ := by
  have horder := projection_order_of_gap hP hP2 hQ hQ2 hζ hα hgap
  have hp := C003B.PositiveTrace.trace_mul_nonneg hR (Matrix.le_iff.mp horder)
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
    C003B.PositiveTrace.rTr_sub, C003B.PositiveTrace.rTr_add,
    C003B.PositiveTrace.rTr_real_smul, hTr] at hp
  linarith


end C149.ProjectionOrder
