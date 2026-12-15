/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Matrix.Order

/-!
# Inverse compression for finite-dimensional isometries
-/

@[expose] public section

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.DRE43InverseCompression

variable {n m : Type*} [Fintype n] [Fintype m]
  [DecidableEq n] [DecidableEq m]

omit [DecidableEq n] in
/-- A rectangular complex isometry is injective, including for an empty
selected index type. -/
theorem isometry_mulVec_injective (J : Matrix n m ℂ) (hJ : Jᴴ * J = 1) :
    Function.Injective J.mulVec := by
  intro x y hxy
  have hh := congrArg (fun v => Jᴴ *ᵥ v) hxy
  simpa only [Matrix.mulVec_mulVec, hJ, Matrix.one_mulVec] using hh

omit [DecidableEq n] [Fintype m] in
/-- Compression of a positive definite matrix by an arbitrary rectangular
isometry is positive definite. There is no nonempty dimension premise. -/
theorem compression_posDef [Finite m] (Q : Matrix n n ℂ) (J : Matrix n m ℂ)
    (hQ : Q.PosDef) (hJ : Jᴴ * J = 1) : (Jᴴ * Q * J).PosDef := by
  let _ := Fintype.ofFinite m
  exact hQ.conjTranspose_mul_mul_same (isometry_mulVec_injective J hJ)

/-- The exact positive residual behind inverse compression. Q and the
compressed matrix are inverted as nonsingular matrices. No commutation
between Q and the selected subspace is required. -/
theorem inverse_compression_residual (Q : Matrix n n ℂ) (J : Matrix n m ℂ)
    (hQ : Q.PosDef) (hJ : Jᴴ * J = 1) :
    let A := Jᴴ * Q * J
    let R := Q⁻¹ * J - J * A⁻¹
    Rᴴ * Q * R = Jᴴ * Q⁻¹ * J - A⁻¹ := by
  dsimp only
  let A := Jᴴ * Q * J
  have hA : A.PosDef := compression_posDef Q J hQ hJ
  have hQd := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  have hAd := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hQiQ : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQd
  have hQQi : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQd
  have hAAi : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAd
  have hleft : (Q⁻¹ * J - J * A⁻¹)ᴴ * Q =
      Jᴴ - A⁻¹ * Jᴴ * Q := by
    simp only [conjTranspose_sub, conjTranspose_mul,
      hQ.inv.isHermitian.eq, hA.inv.isHermitian.eq,
      Matrix.sub_mul]
    rw [Matrix.mul_assoc Jᴴ Q⁻¹ Q, hQiQ, Matrix.mul_one]
  have hcross₁ : Jᴴ * (J * A⁻¹) = A⁻¹ := by
    rw [← Matrix.mul_assoc, hJ, Matrix.one_mul]
  have hcross₂ : (A⁻¹ * Jᴴ * Q) * (Q⁻¹ * J) = A⁻¹ := by
    calc
      _ = A⁻¹ * (Jᴴ * ((Q * Q⁻¹) * J)) := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ := by rw [hQQi, Matrix.one_mul, hJ, Matrix.mul_one]
  have hlast : (A⁻¹ * Jᴴ * Q) * (J * A⁻¹) = A⁻¹ := by
    calc
      _ = A⁻¹ * (A * A⁻¹) := by simp only [A, Matrix.mul_assoc]
      _ = A⁻¹ := by rw [hAAi, Matrix.mul_one]
  change (Q⁻¹ * J - J * A⁻¹)ᴴ * Q * (Q⁻¹ * J - J * A⁻¹) =
    Jᴴ * Q⁻¹ * J - A⁻¹
  rw [hleft, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    hcross₁, hcross₂, hlast, sub_self, sub_zero]
  simp only [Matrix.mul_assoc]

/-- Inverse compression for arbitrary finite complex isometries. It applies
also to an empty selected space and assumes no commutation with Q. -/
theorem inverse_compression (Q : Matrix n n ℂ) (J : Matrix n m ℂ)
    (hQ : Q.PosDef) (hJ : Jᴴ * J = 1) :
    (Jᴴ * Q * J)⁻¹ ≤ Jᴴ * Q⁻¹ * J := by
  apply Matrix.le_iff.mpr
  have hr := hQ.posSemidef.conjTranspose_mul_mul_same
    (Q⁻¹ * J - J * (Jᴴ * Q * J)⁻¹)
  rw [inverse_compression_residual Q J hQ hJ] at hr
  exact hr


end C149.DRE43InverseCompression
