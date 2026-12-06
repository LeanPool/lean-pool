/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

/-!
# Faithful Gibbs weights and the canonical coherent drift

A Hermitian matrix exponential is positive definite. In a positive modular
weight's Hermitian eigenbasis, the Sylvester operator multiplies entry
`(i,j)` by the positive sum of the two modular eigenvalues.
-/

@[expose] public section

open Matrix NormedSpace
open scoped ComplexOrder

noncomputable section

namespace C113.KMSCovariance

variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "Op" => Matrix d d ℂ

/-- The actual Gibbs half weight in Eq. (1), before state normalization. -/
def gibbsWeight (β : ℝ) (H : Op) : Op := exp ((-β / 2) • H)

/-- The matrix exponential of any Hermitian generator is positive definite. -/
theorem hermitian_exp_posDef {A : Op} (hA : A.IsHermitian) :
    (exp A).PosDef := by
  let B : Op := (1 / 2 : ℝ) • A
  have hB : B.IsHermitian := by
    change ((1 / 2 : ℝ) • A)ᴴ = (1 / 2 : ℝ) • A
    simp [Matrix.conjTranspose_smul, hA.eq]
  have hsum : B + B = A := by
    change (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • A = A
    rw [← add_smul, show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, one_smul]
  have hsq : (exp B)ᴴ * exp B = exp A := by
    rw [hB.exp.eq, ← Matrix.exp_add_of_commute B B (Commute.refl B), hsum]
  have hpos : (exp A).PosSemidef := by
    rw [← hsq]
    exact Matrix.posSemidef_conjTranspose_mul_self (exp B)
  exact hpos.posDef_iff_isUnit.mpr (Matrix.isUnit_exp A)

/-- The half weight is faithful for every Hermitian Hamiltonian and real β. -/
theorem gibbsWeight_posDef (β : ℝ) {H : Op} (hH : H.IsHermitian) :
    (gibbsWeight β H).PosDef := by
  apply hermitian_exp_posDef
  change ((-β / 2 : ℝ) • H)ᴴ = (-β / 2 : ℝ) • H
  simp [Matrix.conjTranspose_smul, hH.eq]

/-- Ordinary inverse of the same matrix exponential appearing in thermal
conjugation, identified with the reverse exponential. -/
theorem matrix_exp_inv (A : Op) : (exp A)⁻¹ = exp (-A) := by
  let _ := (Matrix.isUnit_exp A).invertible
  have h := Matrix.exp_add_of_commute A (-A) (Commute.refl A).neg_right
  rw [add_neg_cancel, exp_zero] at h
  calc
    (exp A)⁻¹ = (exp A)⁻¹ * 1 := by rw [mul_one]
    _ = (exp A)⁻¹ * (exp A * exp (-A)) := by rw [← h]
    _ = exp (-A) := Matrix.inv_mul_cancel_left_of_invertible _ _

omit [DecidableEq d] in
/-- Cyclic noncommutative rearrangement used for the change of basis. -/
private theorem sylvester_unitary_transport (U W M C : Op) (hMU : M * U = U * W)
    (hUM : Uᴴ * M = W * Uᴴ) :
    (Uᴴ * C * U) * W + W * (Uᴴ * C * U) = Uᴴ * (C * M + M * C) * U := by
  rw [mul_add, add_mul]
  congr 1
  · calc
      Uᴴ * C * U * W = Uᴴ * C * (U * W) := by rw [Matrix.mul_assoc]
      _ = Uᴴ * C * (M * U) := by rw [hMU]
      _ = Uᴴ * (C * M) * U := by simp only [Matrix.mul_assoc]
  · calc
      W * (Uᴴ * C * U) = (W * Uᴴ) * C * U := by simp only [Matrix.mul_assoc]
      _ = (Uᴴ * M) * C * U := by rw [hUM]
      _ = Uᴴ * (M * C) * U := by simp only [Matrix.mul_assoc]

omit [DecidableEq d] in
/-- The Sylvester operator for a faithful modular weight has zero kernel.
Consequently the canonical coherent completion in Eq. (7) is unique once
the scalar gauge is fixed to that equation. -/
theorem sylvester_injective_of_posDef {M : Op} (hM : M.PosDef) :
    Function.Injective (fun C : Op => C * M + M * C) := by
  classical
  intro B C h
  let X := B - C
  have hX : X * M + M * X = 0 := by
    change (B - C) * M + M * (B - C) = 0
    calc
      (B - C) * M + M * (B - C) =
          (B * M + M * B) - (C * M + M * C) := by
        rw [sub_mul, mul_sub]
        abel
      _ = 0 := sub_eq_zero.mpr h
  let V := hM.isHermitian.eigenvectorUnitary
  let U : Op := V
  let w : d → ℝ := hM.isHermitian.eigenvalues
  let W : Op := diagonal (fun i => (w i : ℂ))
  let Y := Uᴴ * X * U
  have hU : Uᴴ * U = 1 := by
    change (V : Op)ᴴ * V = 1
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self V
  have hU' : U * Uᴴ = 1 := by
    change (V : Op) * (V : Op)ᴴ = 1
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self V
  have hMdecomp : M = U * W * Uᴴ := by
    change M = (V : Op) *
      Matrix.diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues) * (V : Op)ᴴ
    simpa only [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hM.isHermitian.spectral_theorem
  have hMU : M * U = U * W := by
    calc
      M * U = (U * W * Uᴴ) * U := by rw [← hMdecomp]
      _ = U * W := by rw [Matrix.mul_assoc, hU, mul_one]
  have hUM : Uᴴ * M = W * Uᴴ := by
    calc
      Uᴴ * M = Uᴴ * (U * W * Uᴴ) := by rw [← hMdecomp]
      _ = (Uᴴ * U) * W * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = W * Uᴴ := by rw [hU, one_mul]
  have hY : Y * W + W * Y = 0 := by
    change (Uᴴ * X * U) * W + W * (Uᴴ * X * U) = 0
    rw [sylvester_unitary_transport U W M X hMU hUM, hX, mul_zero, zero_mul]
  have hzero : Y = 0 := by
    ext i j
    have hij := congrArg (fun A : Op => A i j) hY
    simp only [W, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.zero_apply] at hij
    have hprod : Y i j * ((w i : ℂ) + (w j : ℂ)) = 0 := by
      linear_combination hij
    have hwi : 0 < w i := hM.eigenvalues_pos i
    have hwj : 0 < w j := hM.eigenvalues_pos j
    have hsum : (w i : ℂ) + (w j : ℂ) ≠ 0 := by
      norm_cast
      linarith
    simpa only [Matrix.zero_apply] using (mul_eq_zero.mp hprod).resolve_right hsum
  have hback : X = U * Y * Uᴴ := by
    calc
      X = (U * Uᴴ) * X * (U * Uᴴ) := by rw [hU', one_mul, mul_one]
      _ = U * Y * Uᴴ := by simp only [Y, Matrix.mul_assoc]
  apply sub_eq_zero.mp
  change X = 0
  rw [hback, hzero, mul_zero, zero_mul]

end C113.KMSCovariance
