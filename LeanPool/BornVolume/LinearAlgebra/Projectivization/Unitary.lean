/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import TauCeti.Topology.Algebra.Projectivization
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The matrix unitary group acting on projective space

A unitary matrix is a linear self-equivalence of `EuclideanSpace ℂ ι`
(`Matrix.UnitaryGroup.toEuclideanLinearEquiv`), which gives a monoid hom
`toEuclideanLinearEquivHom`. Pulling back Mathlib's action of linear equivalences on `ℙ` along it
gives the action of `Matrix.unitaryGroup ι ℂ` on `ℙ ℂ (EuclideanSpace ℂ ι)`
(`instProjectivizationMulAction`), and each unitary acts continuously
(`instProjectivizationContinuousConstSMul`).
-/

@[expose] public section

open Matrix
open scoped LinearAlgebra.Projectivization

namespace Matrix.UnitaryGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A unitary matrix gives a linear self-equivalence of
`EuclideanSpace ℂ ι`. The inverse is the linear map induced by
the conjugate transpose. Euclidean (`PiLp 2`) companion to Mathlib's
`Matrix.UnitaryGroup.toLinearEquiv` (which is for `ι → ℂ`). -/
noncomputable def toEuclideanLinearEquiv (A : Matrix.unitaryGroup ι ℂ) :
    EuclideanSpace ℂ ι ≃ₗ[ℂ] EuclideanSpace ℂ ι :=
  LinearEquiv.ofLinearMap
    (Matrix.toEuclideanLin (A.val : Matrix ι ι ℂ))
    (Matrix.toEuclideanLin (star A.val : Matrix ι ι ℂ))
    (by
      change Matrix.toEuclideanLin (A.val : Matrix ι ι ℂ) ∘ₗ
           Matrix.toEuclideanLin (star A.val : Matrix ι ι ℂ)
         = LinearMap.id
      rw [← Matrix.toLpLin_mul_same 2 (A.val : Matrix ι ι ℂ) (star A.val),
          show (A.val : Matrix ι ι ℂ) * star A.val
                = (1 : Matrix ι ι ℂ) from Unitary.coe_mul_star_self A,
          Matrix.toLpLin_one 2])
    (by
      change Matrix.toEuclideanLin (star A.val : Matrix ι ι ℂ) ∘ₗ
           Matrix.toEuclideanLin (A.val : Matrix ι ι ℂ)
         = LinearMap.id
      rw [← Matrix.toLpLin_mul_same 2 (star A.val : Matrix ι ι ℂ) A.val,
          show (star A.val : Matrix ι ι ℂ) * A.val
                = (1 : Matrix ι ι ℂ) from Unitary.coe_star_mul_self A,
          Matrix.toLpLin_one 2])

lemma toEuclideanLinearEquiv_one :
    toEuclideanLinearEquiv (1 : Matrix.unitaryGroup ι ℂ)
      = LinearEquiv.refl ℂ (EuclideanSpace ℂ ι) := by
  apply LinearEquiv.toLinearMap_injective
  -- Goal: ↑(toEuclideanLinearEquiv 1) = ↑(LinearEquiv.refl ℂ ...)
  --      = LinearMap.id
  change Matrix.toEuclideanLin
        ((1 : Matrix.unitaryGroup ι ℂ).val : Matrix ι ι ℂ)
      = LinearMap.id
  rw [Matrix.UnitaryGroup.one_val]
  exact Matrix.toLpLin_one 2

lemma toEuclideanLinearEquiv_mul (A B : Matrix.unitaryGroup ι ℂ) :
    toEuclideanLinearEquiv (A * B)
      = toEuclideanLinearEquiv A * toEuclideanLinearEquiv B := by
  apply LinearEquiv.toLinearMap_injective
  -- LinearMap-level goal: toEuclideanLin (A*B).val = (toEuclideanLin A.val) ∘ₗ (toEuclideanLin
  -- B.val)
  -- The LinearEquiv * coerces to the LinearMap * = LinearMap.comp (= ∘ₗ).
  change Matrix.toEuclideanLin ((A * B).val : Matrix ι ι ℂ)
      = (Matrix.toEuclideanLin (A.val : Matrix ι ι ℂ)) ∘ₗ
        (Matrix.toEuclideanLin (B.val : Matrix ι ι ℂ))
  rw [Matrix.UnitaryGroup.mul_val, Matrix.toLpLin_mul_same]

/-- The monoid hom from the matrix unitary group to the LinearEquiv
group of `EuclideanSpace ℂ ι`. -/
noncomputable def toEuclideanLinearEquivHom :
    Matrix.unitaryGroup ι ℂ →*
      (EuclideanSpace ℂ ι ≃ₗ[ℂ] EuclideanSpace ℂ ι) where
  toFun := toEuclideanLinearEquiv
  map_one' := toEuclideanLinearEquiv_one
  map_mul' := toEuclideanLinearEquiv_mul

/-! ## Action on projective space -/

/-- `Matrix.unitaryGroup ι ℂ` acts on `ℙ ℂ (EuclideanSpace ℂ ι)`
via the unitary action on the underlying Hilbert space, transported
through Mathlib's `Projectivization.instMulAction` (with `G := V ≃ₗ[ℂ] V`) via `MulAction.compHom`.
-/
noncomputable instance instProjectivizationMulAction :
    MulAction (Matrix.unitaryGroup ι ℂ)
      (ℙ ℂ (EuclideanSpace ℂ ι)) :=
  MulAction.compHom _ toEuclideanLinearEquivHom

/-- The action of each unitary on `ℂℙ^{N-1}` is continuous. -/
instance instProjectivizationContinuousConstSMul :
    ContinuousConstSMul (Matrix.unitaryGroup ι ℂ)
      (ℙ ℂ (EuclideanSpace ℂ ι)) where
  continuous_const_smul U :=
    let e := toEuclideanLinearEquivHom U
    Projectivization.continuous_map e.injective e.toLinearMap.continuous_of_finiteDimensional

end Matrix.UnitaryGroup
