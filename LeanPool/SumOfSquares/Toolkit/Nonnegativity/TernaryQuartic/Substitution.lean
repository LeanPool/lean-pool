/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Adjugate
import LeanPool.SumOfSquares.SumsOfSquares

/-!
# Ternary quartics: linear substitutions

* `SoS.TernaryQuartic.linearSubst M f`: the polynomial `f (M x)`, for a square matrix `M`.
  It has the degree of homogeneity of `f`, and if it is a sum of squares and `M` is invertible,
  so is `f = (linearSubst M f) (M⁻¹ x)`.
* `SoS.TernaryQuartic.exists_isUnit_det_mulVec_single_eq`: every `v ≠ 0` is `M eᵢ` for an
  invertible `M`.
-/

@[expose] public section

namespace SoS.TernaryQuartic

open MvPolynomial

variable {σ : Type*} [Fintype σ]

/-- The linear substitution `f(x) ↦ f(M x)`. -/
noncomputable def linearSubst (M : Matrix σ σ ℝ) : MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial σ ℝ :=
  aeval fun i ↦ ∑ j, C (M i j) * X j

theorem eval_linearSubst (M : Matrix σ σ ℝ) (f : MvPolynomial σ ℝ) (x : σ → ℝ) :
    eval x (linearSubst M f) = eval (M.mulVec x) f := by
  rw [linearSubst, aeval_def, eval_eval₂, ← eval₂_id]
  congr 1
  · exact RingHom.ext eval_C
  · ext i
    simp [Matrix.mulVec, dotProduct]

theorem isHomogeneous_linearSubst (M : Matrix σ σ ℝ) {f : MvPolynomial σ ℝ} {n : ℕ}
    (hf : f.IsHomogeneous n) : (linearSubst M f).IsHomogeneous n := by
  rw [← one_mul n]
  exact hf.aeval _ fun i ↦ IsHomogeneous.sum _ _ 1 fun j _ ↦ isHomogeneous_C_mul_X (M i j) j

/-- If `f (M x)` is a sum of squares for an invertible `M`, so is `f`. -/
theorem isSumSq_of_isSumSq_linearSubst [DecidableEq σ] {M : Matrix σ σ ℝ} (hM : IsUnit M.det)
    {f : MvPolynomial σ ℝ} (h : IsSumSq (linearSubst M f)) : IsSumSq f := by
  have hf : f = linearSubst M⁻¹ (linearSubst M f) := MvPolynomial.funext fun x ↦ by
    rw [eval_linearSubst, eval_linearSubst, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM,
      Matrix.one_mulVec]
  rw [hf]
  exact h.map _

/-- Every `v ≠ 0` is the image of a basis vector under an invertible matrix. -/
theorem exists_isUnit_det_mulVec_single_eq [DecidableEq σ] (i : σ) {v : σ → ℝ} (hv : v ≠ 0) :
    ∃ M : Matrix σ σ ℝ, IsUnit M.det ∧ M.mulVec (Pi.single i 1) = v := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  refine ⟨((1 : Matrix σ σ ℝ).updateCol j v).submatrix id (Equiv.swap i j), ?_, ?_⟩
  · rw [Matrix.det_permute', ← Matrix.cramer_apply, Matrix.cramer_one]
    simpa using hj
  · ext k
    simp

end SoS.TernaryQuartic
