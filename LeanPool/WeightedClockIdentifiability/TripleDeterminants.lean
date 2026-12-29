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

/-! DRE11's degree-three determinant observation. This is an actual diagonal
update of an arbitrary finite transfer matrix, not an assumed cubic model. -/

@[expose] public section

namespace CXS6106n.TripleDeterminants
open Matrix
variable {E K : Type*} [Fintype E] [DecidableEq E] [CommRing K]

/-- The diagonal increment supported on the three selected coordinates. -/
def tripleIncrement (e f g : E) (d : K) : E → K :=
  fun i => if i = e ∨ i = f ∨ i = g then d else 0

/-- The principal determinant on the two selected coordinates. -/
def principal2 (X : Matrix E E K) (e f : E) : K :=
  X e e * X f f - X e f * X f e

/-- The principal determinant on the three selected coordinates. -/
def principal3 (X : Matrix E E K) (e f g : E) : K :=
  (X.submatrix (![e,f,g]) (![e,f,g])).det

theorem triple_det (X : Matrix E E K) (e f g : E)
    (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) (d : K) :
    (1 + diagonal (tripleIncrement e f g d) * X).det =
      1 + d * (X e e + X f f + X g g) +
      d ^ 2 * (principal2 X e f + principal2 X e g + principal2 X f g) +
      d ^ 3 * principal3 X e f g := by
  let U : Matrix E (Fin 3) K := fun i t => if i = ![e,f,g] t then 1 else 0
  let V : Matrix (Fin 3) E K := fun t j => d * X (![e,f,g] t) j
  have hf : diagonal (tripleIncrement e f g d) * X = U * V := by
    ext i j
    change (∑ k, diagonal (tripleIncrement e f g d) i k * X k j) =
      ∑ t : Fin 3, U i t * V t j
    simp only [Matrix.diagonal, ite_mul, zero_mul, U, V, Fin.sum_univ_succ]
    simp only [tripleIncrement, Matrix.cons_val_zero]
    by_cases hi : i = e
    · subst i
      simp [hef, heg]
    · by_cases hj : i = f
      · subst i
        simp [hef.symm, hfg]
      · by_cases hk : i = g
        · subst i
          simp [heg.symm, hfg.symm]
        · simp [hi, hj, hk]
  rw [hf, Matrix.det_one_add_mul_comm, Matrix.det_fin_three]
  have hv : ∀ i j, (V * U) i j = d * X (![e,f,g] i) (![e,f,g] j) := by
    intro i j
    change (∑ k, V i k * U k j) = _
    simp [V, U, mul_ite]
  simp [Matrix.add_apply, hv, principal2, principal3,
    Matrix.det_fin_three, Matrix.submatrix]
  ring

end CXS6106n.TripleDeterminants
