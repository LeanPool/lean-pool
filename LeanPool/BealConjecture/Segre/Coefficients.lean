/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin

/-! # Coefficients in the Segre development -/

@[expose] public section

namespace OAI.NumberTheory.Beal.Segre

variable {n : ℕ} {F : Type*} [NonUnitalNonAssocSemiring F]

/-- Coefficients of the product of the two short polynomials. -/
def coeff (x : Bool × Fin n → F) (k : ℕ) : F :=
  ∑ i : Fin n, ∑ j : Fin n,
    if (i : ℕ) + (j : ℕ) = k then x (false,i) * x (true,j) else 0

lemma map_coeff {F' : Type*} [NonUnitalNonAssocSemiring F']
    {G : Type*} [FunLike G F F'] [AddMonoidHomClass G F F'] [MulHomClass G F F']
    (f : G) (x : Bool × Fin n → F) (k : ℕ) :
    f (coeff x k) = coeff (fun i => f (x i)) k := by
  simp only [coeff, map_sum, apply_ite f, map_mul, map_zero]

lemma coeff_of_ge (x : Bool × Fin n → F) {k : ℕ} (hk : 2 * n - 1 ≤ k) :
    coeff x k = 0 :=
  Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    ite_eq_right (by omega)

end OAI.NumberTheory.Beal.Segre
