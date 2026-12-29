/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Singleton and pair principal determinant identities for actual diagonal
barrier updates. These connect the physical determinant response to the
scalar observation equations used by ObservationSeparation. -/

@[expose] public section

open Matrix
namespace CXS6106n.SparseDeterminants
variable {E K : Type*} [Fintype E] [DecidableEq E] [CommRing K]

/-- The increment of amplitude `d` supported on one edge. -/
def singletonIncrement (e : E) (d : K) : E → K := fun i => if i = e then d else 0
/-- The common increment of amplitude `d` on the selected pair of edges. -/
def pairIncrement (e f : E) (d : K) : E → K := fun i => if i = e ∨ i = f then d else 0

theorem singleton_det (X : Matrix E E K) (e : E) (d : K) :
    (1 + diagonal (singletonIncrement e d) * X).det = 1 + d * X e e := by
  let U : Matrix E (Fin 1) K := fun i _ => if i = e then 1 else 0
  let V : Matrix (Fin 1) E K := fun _ j => d * X e j
  have hf : diagonal (singletonIncrement e d) * X = U * V := by
    ext i j
    change (∑ k, diagonal (singletonIncrement e d) i k * X k j) = ∑ t : Fin 1, U i t * V t j
    simp [Matrix.diagonal, singletonIncrement, U, V, ite_mul]
    by_cases hi : i = e <;> simp [hi]
  rw [hf, Matrix.det_one_add_mul_comm]
  have hv : ∀ i j, (V * U) i j = d * X e e := by
    intro i j
    change (∑ k, V i k * U k j) = _
    simp [V,U, mul_ite]
  simp [Matrix.add_apply, hv]

theorem pair_det (X : Matrix E E K) (e f : E) (hef : e ≠ f) (d : K) :
    (1 + diagonal (pairIncrement e f d) * X).det =
      1 + d * (X e e + X f f) + d^2 * (X e e * X f f - X e f * X f e) := by
  let U : Matrix E (Fin 2) K := fun i t => if i = ![e,f] t then 1 else 0
  let V : Matrix (Fin 2) E K := fun t j => d * X (![e,f] t) j
  have hf : diagonal (pairIncrement e f d) * X = U * V := by
    ext i j
    change (∑ k, diagonal (pairIncrement e f d) i k * X k j) = ∑ t : Fin 2, U i t * V t j
    simp only [Matrix.diagonal, ite_mul, zero_mul, U, V, Fin.sum_univ_succ]
    simp only [pairIncrement, Matrix.cons_val_zero]
    by_cases hi : i = e
    · subst i
      simp [hef]
    · by_cases hj : i = f
      · subst i
        simp [hef.symm]
      · simp [hi,hj]
  rw [hf, Matrix.det_one_add_mul_comm, Matrix.det_fin_two]
  have hv : ∀ i j, (V * U) i j = d * X (![e,f] i) (![e,f] j) := by
    intro i j
    change (∑ k, V i k * U k j) = _
    simp [V, U, mul_ite]
  simp only [Matrix.add_apply, hv, Matrix.one_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, ↓reduceIte]
  norm_num
  ring

end CXS6106n.SparseDeterminants
