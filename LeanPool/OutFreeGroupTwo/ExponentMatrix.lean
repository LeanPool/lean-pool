/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The action of the automorphisms of a free group on the exponent sums

An automorphism of the free group on a finite type `α` acts on its abelianisation `ℤ^α`, by an
invertible integral matrix.

## Main definitions

* `exponentSums`: the homomorphism `FreeGroup α → ℤ^α` whose coordinates are the sums of the
  exponents of the generators;
* `toGL`: the homomorphism `Aut(FreeGroup α) → GL(α, ℤ)`; the column `a` of `toGL φ` gives the
  exponent sums of `φ a`.
-/

@[expose] public section

namespace LeanPool.OutFreeGroupTwo

open FreeGroup (of)

variable {α : Type*} [DecidableEq α]

/-- The sums of the exponents of the generators, a homomorphism `FreeGroup α → ℤ^α`. -/
def exponentSums : FreeGroup α →* Multiplicative (α → ℤ) :=
  FreeGroup.lift fun a => .ofAdd (Pi.single a 1)

@[simp] lemma exponentSums_of (a : α) :
    (exponentSums (of a)).toAdd = Pi.single a 1 := by
  simp [exponentSums]

variable [Fintype α]

/-- The matrix of the exponent sums of the images of the generators. -/
def exponentMatrix (φ : MulAut (FreeGroup α)) : Matrix α α ℤ :=
  .of fun i a => (exponentSums (φ (of a))).toAdd i

lemma exponentSums_apply (φ : MulAut (FreeGroup α)) (w : FreeGroup α) :
    (exponentSums (φ w)).toAdd = (exponentMatrix φ).mulVec (exponentSums w).toAdd := by
  let f : FreeGroup α →* Multiplicative (α → ℤ) := exponentSums.comp φ.toMonoidHom
  let g : FreeGroup α →* Multiplicative (α → ℤ) :=
    (AddMonoidHom.toMultiplicative (Matrix.mulVecLin (exponentMatrix φ)).toAddMonoidHom).comp
      exponentSums
  have h : f = g := by
    ext1 a
    refine Multiplicative.toAdd.injective ?_
    change (exponentSums (φ (of a))).toAdd =
      (exponentMatrix φ).mulVec (exponentSums (of a)).toAdd
    rw [exponentSums_of, Matrix.mulVec_single_one]
    rfl
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h w)

/-- The action of the automorphisms of the free group on the exponent sums. -/
def toGL : MulAut (FreeGroup α) →* GL α ℤ :=
  MonoidHom.toHomUnits
    { toFun := exponentMatrix
      map_one' := by
        ext i a
        simp [exponentMatrix, Matrix.one_apply, Pi.single_apply]
      map_mul' := fun φ ψ => by
        ext i a
        change (exponentSums (φ (ψ (of a)))).toAdd i = _
        rw [exponentSums_apply]
        rfl }

lemma toGL_apply (φ : MulAut (FreeGroup α)) (i a : α) :
    toGL φ i a = (exponentSums (φ (of a))).toAdd i := rfl

/-- The inner automorphisms act trivially. -/
lemma toGL_conj (w : FreeGroup α) : toGL (MulAut.conj w) = 1 := by
  refine Units.ext (Matrix.ext fun i a => ?_)
  have h : exponentSums (w * of a * w⁻¹) = exponentSums (of a) := by
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  rw [toGL_apply, MulAut.conj_apply, h, exponentSums_of,
    Units.val_one, Matrix.one_apply, Pi.single_apply]

end LeanPool.OutFreeGroupTwo
