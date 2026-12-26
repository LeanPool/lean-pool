/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Reseaux.ThomsonPrinciple
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Block elimination and boundary response

The equation C + D X = 0 encodes the interior equations for boundary basis
vectors. The response is A + B X. The determinant identity only needs
this equation, even if D is singular; when D is invertible the response
is the usual Schur complement. -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped Matrix BigOperators

namespace Theorie.Reseaux

variable {m n R : Type*} [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n] [CommRing R]

omit [Fintype m] [DecidableEq m] in
/-- The response obtained from solving the interior equations is the Schur
    complement when the interior block is invertible. -/
theorem block_response_eq_schur
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R)
    (D : Matrix n n R) [Invertible D] (X : Matrix n m R)
    (h : C + D * X = 0) :
    A + B * X = A - B * ⅟D * C := by
  have h' : ⅟D * C + X = 0 := by
    have hh := congrArg (fun M : Matrix n m R => ⅟D * M) h
    simpa only [Matrix.mul_add, ← Matrix.mul_assoc, invOf_mul_self,
      Matrix.one_mul, Matrix.mul_zero] using hh
  have hx : X = -(⅟D * C) := by
    calc
      X = (⅟D * C + X) - ⅟D * C := by abel
      _ = -(⅟D * C) := by rw [h', zero_sub]
  rw [hx, Matrix.mul_neg, sub_eq_add_neg, Matrix.mul_assoc]

/-- Elimination using an actual solution of the interior equations.
    No invertibility of the interior block is required. -/
theorem det_fromBlocks_eq_of_interior_solution
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R)
    (D : Matrix n n R) (X : Matrix n m R) (h : C + D * X = 0) :
    (Matrix.fromBlocks A B C D).det = D.det * (A + B * X).det := by
  have hmul :
      Matrix.fromBlocks A B C D *
        Matrix.fromBlocks (1 : Matrix m m R) 0 X (1 : Matrix n n R) =
      Matrix.fromBlocks (A + B * X) B 0 D := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, zero_add, h]
  have hd := congrArg Matrix.det hmul
  simp only [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
    mul_one, Matrix.det_fromBlocks_zero₂₁] at hd
  exact hd.trans (mul_comm _ _)

/-- Scalar boundary response for a single free boundary vertex, with the
    interior unknown written as a vector. Empty interior is permitted. -/
theorem det_fromBlocks_unit_eq_of_interior_solution
    (A : Matrix Unit Unit R) (B : Matrix Unit n R) (C : Matrix n Unit R)
    (D : Matrix n n R) (x : n → R)
    (h : ∀ i : n, C i () + (D *ᵥ x) i = 0) :
    (Matrix.fromBlocks A B C D).det = D.det * (A () () + (B *ᵥ x) ()) := by
  let X : Matrix n Unit R := Matrix.of (fun i _ => x i)
  have hx : C + D * X = 0 := by
    ext i j
    cases j
    change C i () + (D *ᵥ x) i = 0
    exact h i
  have hscalar : (A + B * X).det = A () () + (B *ᵥ x) () := by
    calc
      (A + B * X).det = (A + B * X) default default :=
        Matrix.det_unique (A + B * X)
      _ = A () () + (B *ᵥ x) () := by rfl
  rw [det_fromBlocks_eq_of_interior_solution A B C D X hx, hscalar]

end Theorie.Reseaux
