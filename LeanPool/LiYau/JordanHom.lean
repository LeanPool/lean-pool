/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Semisimple
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! # Semisimplicity on the space of linear maps -/

@[expose] public section

open Set Polynomial
namespace LiYau
noncomputable section
namespace Jordan
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable {S D : Module.End ℝ E} {T N : Module.End ℝ F}

/-- Postcompose each linear map with the codomain endomorphism T. -/
def post (E : Type*) [AddCommGroup E] [Module ℝ E] (T : Module.End ℝ F) :
    Module.End ℝ (E →ₗ[ℝ] F) := T.compRight ℝ

/-- Precompose each linear map with the domain endomorphism S. -/
def pre (F : Type*) [AddCommGroup F] [Module ℝ F] (S : Module.End ℝ E) :
    Module.End ℝ (E →ₗ[ℝ] F) := S.lcomp ℝ F

theorem post_pow (T : Module.End ℝ F) (n : ℕ) (g : E →ₗ[ℝ] F) (v : E) :
    (post E T ^ n) g v = (T ^ n) (g v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact congrArg T ih

theorem pre_pow (S : Module.End ℝ E) (n : ℕ) (g : E →ₗ[ℝ] F) (v : E) :
    (pre F S ^ n) g v = g ((S ^ n) v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ]
    exact ih _

theorem post_aeval (T : Module.End ℝ F) (p : ℝ[X]) (g : E →ₗ[ℝ] F) (v : E) :
    aeval (post E T) p g v = aeval T p (g v) := by
  induction p using Polynomial.induction_on' with
  | add p q i j => simp [i,j]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, aeval_C, aeval_C, map_pow, map_pow,
      aeval_X, aeval_X]
    exact congrArg (a • ·) (post_pow T n g v)

theorem pre_aeval (S : Module.End ℝ E) (p : ℝ[X]) (g : E →ₗ[ℝ] F) (v : E) :
    aeval (pre F S) p g v = g (aeval S p v) := by
  induction p using Polynomial.induction_on' with
  | add p q i j => simp [i,j]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, aeval_C, aeval_C, map_pow, map_pow,
      aeval_X, aeval_X]
    change a • (pre F S ^ n) g v = g (a • (S^n) v)
    rw [pre_pow,map_smul]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
theorem semisimple (s : S.IsSemisimple) (t : T.IsSemisimple) :
    Module.End.IsSemisimple (post E T - pre F S) := by
  apply Module.End.IsSemisimple.sub_of_commute (show Commute (post E T) (pre F S) from rfl)
  · apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero t.minpoly_squarefree
    ext g v
    rw [post_aeval,minpoly.aeval];rfl
  · apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero s.minpoly_squarefree
    ext g v
    rw [pre_aeval,minpoly.aeval]
    simp

end Jordan
end
end LiYau
