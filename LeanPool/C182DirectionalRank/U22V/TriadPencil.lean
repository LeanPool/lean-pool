/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
Anchor: DRE16/TRIAD.md. The exact determinant of the shifted three-tag Gram matrix
over any characteristic-zero field with conjugate reciprocal phases.
-/

@[expose] public section
noncomputable section
namespace U22V
open scoped BigOperators
/-- The three-tag matrix with diagonal `t`, adjacent couplings `1/2` and corners `w/2` and `z/2`. -/
def triadPencil {K : Type*} [Field K] (t z w : K) : Matrix (Fin 3) (Fin 3) K :=
  !![t, 1/2, w/2; 1/2, t, 1/2; z/2, 1/2, t]
theorem triad_det {K : Type*} [Field K] [CharZero K] (t z w : K) (h : z * w = 1) :
    (triadPencil t z w).det = t^3-3*t/4+(z+w)/8 := by
  rw [Matrix.det_fin_three];simp [triadPencil]
  linear_combination -(t/4)*h
end U22V
