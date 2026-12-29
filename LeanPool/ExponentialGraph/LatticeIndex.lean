/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Basify
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar

/-! # Index of the image of a nonsingular integer matrix -/

public section
namespace ExponentialGraph
open Matrix

/-- A square integral matrix with nonzero determinant has image index equal
to the absolute value of its determinant. -/
theorem index_mulVec_range {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (hA : A.det ≠ 0) :
    (LinearMap.range A.toLin').toAddSubgroup.index = A.det.natAbs := by
  classical
  have hInj : Function.Injective A.toLin' := Matrix.mulVec_injective_of_det_ne_zero hA
  let e := LinearEquiv.ofInjective A.toLin' hInj
  let b := (Pi.basisFun ℤ ι).map e
  rw [AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ ι) _ b]
  congr 1
  rw [Module.Basis.det_apply]
  congr 1
  ext i j
  change (A.toLin' (Pi.basisFun ℤ ι j)) i = A i j
  rw [Pi.basisFun_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
    Matrix.col_apply]

end ExponentialGraph
