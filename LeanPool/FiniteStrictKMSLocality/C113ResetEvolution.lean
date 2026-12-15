/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113ResetSemigroup

/-! Actual forward exponentials preserve the normalized Gibbs state and
matrix trace. These are derived analytic evolution identities, not CP,
trace-norm contraction, primitivity or mixing claims. -/

@[expose] public section

open Matrix
open scoped C113 MatrixOrder ComplexOrder Matrix.Norms.Elementwise
namespace C113
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
variable {k : Type*} [Fintype k]

theorem gibbsResetGenerator_annihilate
    (β : ℝ) (E d : n → ℝ) (L : k → Matrix n n ℂ) (a : ℝ)
    (hL : ∀ j, modularDiagonal (gibbsMass β E) * (L j)ᴴ =
      L j * modularDiagonal (gibbsMass β E)) :
    gibbsResetGenerator β E d L a * resetProjection (diagonalGibbs β E) = 0 ∧
      resetProjection (diagonalGibbs β E) * gibbsResetGenerator β E d L a = 0 := by
  obtain ⟨hKP,hPK⟩ := gibbsResetBase_annihilate β E d L a hL
  have hPP := resetProjection_idempotent (diagonalGibbs_trace β E)
  have hr : (resetProjection (diagonalGibbs β E) - 1) *
      resetProjection (diagonalGibbs β E) = 0 := by rw [sub_mul, hPP, one_mul, sub_self]
  have hl : resetProjection (diagonalGibbs β E) *
      (resetProjection (diagonalGibbs β E) - 1) = 0 := by rw [mul_sub, hPP, mul_one, sub_self]
  constructor
  · rw [gibbsResetGenerator, add_mul, hKP, zero_add]
    change (((a : ℂ) • (resetProjection (diagonalGibbs β E) - 1)).comp
      (resetProjection (diagonalGibbs β E))) = 0
    rw [ContinuousLinearMap.smul_comp]
    change (a : ℂ) • ((resetProjection (diagonalGibbs β E) - 1) *
      resetProjection (diagonalGibbs β E)) = 0
    rw [hr]
    ext X i j
    simp
  · rw [gibbsResetGenerator, mul_add, hPK, zero_add]
    change ((resetProjection (diagonalGibbs β E)).comp
      ((a : ℂ) • (resetProjection (diagonalGibbs β E) - 1))) = 0
    rw [ContinuousLinearMap.comp_smul]
    change (a : ℂ) • (resetProjection (diagonalGibbs β E) *
      (resetProjection (diagonalGibbs β E) - 1)) = 0
    rw [hl]
    ext X i j
    simp

theorem gibbs_reset_evolution_reset_right
    (β : ℝ) (E d : n → ℝ) (L : k → Matrix n n ℂ)
    (hL : ∀ j, modularDiagonal (gibbsMass β E) * (L j)ᴴ =
      L j * modularDiagonal (gibbsMass β E)) (t a : ℝ) :
    NormedSpace.exp ((t : ℂ) • gibbsResetGenerator β E d L a) *
      resetProjection (diagonalGibbs β E) = resetProjection (diagonalGibbs β E) := by
  let A := Matrix n n ℂ →L[ℂ] Matrix n n ℂ
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have hGP := (gibbsResetGenerator_annihilate β E d L a hL).1
  have h : SemiconjBy (resetProjection (diagonalGibbs β E)) (0 : A)
      ((t : ℂ) • gibbsResetGenerator β E d L a) := by
    change _ * 0 = ((t : ℂ) • _) * _
    rw [mul_zero]
    change 0 = (((t : ℂ) • gibbsResetGenerator β E d L a).comp
      (resetProjection (diagonalGibbs β E)))
    rw [ContinuousLinearMap.smul_comp]
    change 0 = (t : ℂ) • (gibbsResetGenerator β E d L a * resetProjection (diagonalGibbs β E))
    rw [hGP]
    ext X i j
    simp
  have hexp := h.exp_right
  unfold SemiconjBy at hexp
  erw [NormedSpace.exp_zero, mul_one] at hexp
  exact hexp.symm

theorem gibbs_reset_evolution_reset_left
    (β : ℝ) (E d : n → ℝ) (L : k → Matrix n n ℂ)
    (hL : ∀ j, modularDiagonal (gibbsMass β E) * (L j)ᴴ =
      L j * modularDiagonal (gibbsMass β E)) (t a : ℝ) :
    resetProjection (diagonalGibbs β E) *
      NormedSpace.exp ((t : ℂ) • gibbsResetGenerator β E d L a) =
        resetProjection (diagonalGibbs β E) := by
  let A := Matrix n n ℂ →L[ℂ] Matrix n n ℂ
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have hPG := (gibbsResetGenerator_annihilate β E d L a hL).2
  have h : SemiconjBy (resetProjection (diagonalGibbs β E))
      ((t : ℂ) • gibbsResetGenerator β E d L a) (0 : A) := by
    change _ * ((t : ℂ) • _) = 0 * _
    rw [zero_mul]
    change ((resetProjection (diagonalGibbs β E)).comp
      ((t : ℂ) • gibbsResetGenerator β E d L a)) = 0
    rw [ContinuousLinearMap.comp_smul]
    change (t : ℂ) • (resetProjection (diagonalGibbs β E) * gibbsResetGenerator β E d L a) = 0
    rw [hPG]
    ext X i j
    simp
  have hexp := h.exp_right
  unfold SemiconjBy at hexp
  erw [NormedSpace.exp_zero, one_mul] at hexp
  exact hexp

theorem gibbs_reset_evolution_stationary
    (β : ℝ) (E d : n → ℝ) (L : k → Matrix n n ℂ)
    (hL : ∀ j, modularDiagonal (gibbsMass β E) * (L j)ᴴ =
      L j * modularDiagonal (gibbsMass β E)) (t a : ℝ) :
    NormedSpace.exp ((t : ℂ) • gibbsResetGenerator β E d L a)
      (diagonalGibbs β E) = diagonalGibbs β E := by
  have h := congrArg (fun T : Matrix n n ℂ →L[ℂ] Matrix n n ℂ => T (diagonalGibbs β E))
    (gibbs_reset_evolution_reset_right β E d L hL t a)
  simpa only [mul_apply_eq_comp, resetProjection_apply,
    diagonalGibbs_trace, one_smul] using h

theorem gibbs_reset_evolution_trace_preserving
    (β : ℝ) (E d : n → ℝ) (L : k → Matrix n n ℂ)
    (hL : ∀ j, modularDiagonal (gibbsMass β E) * (L j)ᴴ =
      L j * modularDiagonal (gibbsMass β E)) (t a : ℝ) (X : Matrix n n ℂ) :
    Matrix.trace (NormedSpace.exp ((t : ℂ) • gibbsResetGenerator β E d L a) X) =
      Matrix.trace X := by
  have h := congrArg (fun T : Matrix n n ℂ →L[ℂ] Matrix n n ℂ => Matrix.trace (T X))
    (gibbs_reset_evolution_reset_left β E d L hL t a)
  simpa only [mul_apply_eq_comp, resetProjection_apply,
    Matrix.trace_smul, diagonalGibbs_trace, smul_eq_mul, mul_one] using h

end
end C113
