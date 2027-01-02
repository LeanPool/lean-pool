/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.Defs

/-!
# Matrix units

A family of matrix units indexed by a finite type is an action of
square matrices (over the prime semiring) on the left.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM

/-- A system of matrix units in a semiring `R` indexed by a finite type `I`. -/
@[ext]
structure MatrixUnits (I R : Type*) [Fintype I] [Semiring R] where
  /-- The matrix unit attached to each pair of indices. -/
  e : I → I → R
  mul_same (i j k : I) : e i j * e j k = e i k
  mul_ne (i j k l : I) : j ≠ k → e i j * e k l = 0
  sum : ∑ i, e i i = 1

namespace MatrixUnits
variable {I J R S : Type*} [Fintype I] [Fintype J] [Semiring R] [Semiring S]
variable (m : MatrixUnits I R)

lemma mul [DecidableEq I] (i j k l : I) :
    m.e i j * m.e k l = if j = k then m.e i l else 0 := by
  split
  · subst k
    apply m.mul_same
  · apply m.mul_ne
    assumption

/-- The image of a system of matrix units under a ring homomorphism. -/
@[simps]
def map {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) :
    MatrixUnits I S where
  e i j := f (m.e i j)
  mul_same i j k := by rw [← map_mul, m.mul_same]
  mul_ne i j k l h := by rw [← map_mul, m.mul_ne _ _ _ _ h, map_zero]
  sum := by rw [← map_sum, m.sum, map_one]

/-- Matrix units reindexed along an equivalence `J ≃ I`. -/
@[simps]
def submatrix (a : J ≃ I) : MatrixUnits J R where
  e i j := m.e (a i) (a j)
  mul_same _ _ _ := m.mul_same _ _ _
  mul_ne _ _ _ _ h := m.mul_ne _ _ _ _ (a.injective.ne h)
  sum := (a.sum_comp (fun i => m.e i i)).trans m.sum

/-- The trivial system of matrix units on a one-element index type. -/
@[simps]
def singleton (I R : Type*) [Fintype I] [Unique I] [Semiring R] :
    MatrixUnits I R where
  e _ _ := 1
  mul_same _ _ _ := one_mul _
  mul_ne _ _ _ _ h := (h (Subsingleton.elim ..)).elim
  sum := Fintype.sum_unique _

end MatrixUnits

end OAI.NumberTheory.BSD.RADCOM
