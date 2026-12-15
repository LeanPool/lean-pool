/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113ResetBaseChannel

/-! Actual source Eq41 state-deviation identity. No trace-norm contraction or
mixing conclusion is assumed or asserted in this module. -/

@[expose] public section

noncomputable section
open Matrix
open scoped C113 ComplexOrder MatrixOrder Matrix.Norms.Elementwise
namespace C113
variable {n k : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype k]

theorem gibbs_base_evolution_stationary (β : ℝ) (E d : n → ℝ)
    (L : k → Matrix n n ℂ)
    (hL : ∀ j, modularDiagonal (gibbsMass β E) * (L j)ᴴ =
      L j * modularDiagonal (gibbsMass β E)) (t a : ℝ) :
    (NormedSpace.exp ((t : ℂ) • gibbsResetBase β E d L a) :
      Matrix n n ℂ →L[ℂ] Matrix n n ℂ) (diagonalGibbs β E) = diagonalGibbs β E := by
  let A := Matrix n n ℂ →L[ℂ] Matrix n n ℂ
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have hKP := (gibbsResetBase_annihilate β E d L a hL).1
  have h : SemiconjBy (resetProjection (diagonalGibbs β E)) (0 : A)
      ((t : ℂ) • gibbsResetBase β E d L a) := by
    change _ * 0 = ((t : ℂ) • _) * _
    rw [mul_zero]
    change 0 = (((t : ℂ) • gibbsResetBase β E d L a).comp
      (resetProjection (diagonalGibbs β E)))
    rw [ContinuousLinearMap.smul_comp]
    change 0 = (t : ℂ) • (gibbsResetBase β E d L a * resetProjection (diagonalGibbs β E))
    rw [hKP]
    ext X i j
    simp
  have he : (NormedSpace.exp ((t : ℂ) • gibbsResetBase β E d L a) : A) *
      resetProjection (diagonalGibbs β E) = resetProjection (diagonalGibbs β E) := by
    have hexp := h.exp_right
    unfold SemiconjBy at hexp
    erw [NormedSpace.exp_zero, mul_one] at hexp
    exact hexp.symm
  have hv := congrArg (fun T : A => T (diagonalGibbs β E)) he
  have hp : resetProjection (diagonalGibbs β E) (diagonalGibbs β E) = diagonalGibbs β E := by
    change Matrix.trace (diagonalGibbs β E) • diagonalGibbs β E = diagonalGibbs β E
    rw [diagonalGibbs_trace, one_smul]
  change (NormedSpace.exp ((t : ℂ) • gibbsResetBase β E d L a) : A)
    (resetProjection (diagonalGibbs β E) (diagonalGibbs β E)) =
      resetProjection (diagonalGibbs β E) (diagonalGibbs β E) at hv
  rw [hp] at hv
  exact hv

/-- The actual full source evolution relative to the normalized Gibbs target,
expressed through the actual base evolution of the initial deviation. -/
theorem gibbs_reset_evolution_deviation (β : ℝ) (E d : n → ℝ)
    (L : k → Matrix n n ℂ)
    (hL : ∀ j, modularDiagonal (gibbsMass β E) * (L j)ᴴ =
      L j * modularDiagonal (gibbsMass β E)) (t a : ℝ)
    (X : Matrix n n ℂ) (hX : Matrix.trace X = 1) :
    (NormedSpace.exp ((t : ℂ) • gibbsResetGenerator β E d L a) :
      Matrix n n ℂ →L[ℂ] Matrix n n ℂ) X - diagonalGibbs β E =
      (Real.exp (-a*t) : ℂ) •
        (NormedSpace.exp ((t : ℂ) • gibbsResetBase β E d L a) :
          Matrix n n ℂ →L[ℂ] Matrix n n ℂ) (X - diagonalGibbs β E) := by
  rw [gibbs_reset_semigroup_action β E d L hL t a, hX, one_smul,
    map_sub, gibbs_base_evolution_stationary β E d L hL t a]
  module

end C113
