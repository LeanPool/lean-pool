/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.InteriorDirection
import Mathlib.Topology.Bases

/-!
# Coordinates for interior directions

The first coordinate identifies the interior unit segment with the open interval `(0, 1)`. This
gives the scalar direction coordinate used for support-face endpoints in the common-direction
paper.
-/

@[expose] public section

open scoped NNReal

namespace LPP.Busemann

/-- The first coordinate identifies an interior direction along the unit-sum
segment, as used in eq:face-ends of the no-three-geodesics argument. -/
noncomputable def directionCoordinateHomeomorph :
    InteriorDirection ≃ₜ Set.Ioo (0 : ℝ) 1 where
  toFun ξ := ⟨(ξ.val.1 : ℝ), by
    constructor
    · exact_mod_cast ξ.property.1
    · have hp : 0 < (ξ.val.2 : ℝ) := by exact_mod_cast ξ.property.2.1
      linarith only [ξ.property.2.2, hp]⟩
  invFun t := ⟨(Real.toNNReal t.val, Real.toNNReal (1 - t.val)), by
    constructor
    · exact Real.toNNReal_pos.mpr t.property.1
    constructor
    · exact Real.toNNReal_pos.mpr (sub_pos.mpr t.property.2)
    · rw [Real.coe_toNNReal _ t.property.1.le,
        Real.coe_toNNReal _ (sub_nonneg.mpr t.property.2.le)]
      ring⟩
  left_inv ξ := by
    apply Subtype.ext
    apply Prod.ext
    · exact Real.toNNReal_coe
    · have heq : 1 - (ξ.val.1 : ℝ) = (ξ.val.2 : ℝ) := by
        linarith only [ξ.property.2.2]
      change Real.toNNReal (1 - (ξ.val.1 : ℝ)) = ξ.val.2
      rw [heq, Real.toNNReal_coe]
  right_inv t := by
    apply Subtype.ext
    exact Real.coe_toNNReal _ t.property.1.le
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The first real coordinate uniquely determines an interior direction,
as used in the direction ordering of eq:face-ends. -/
theorem interiorDirection_eq_of_first_coordinate {ξ ζ : InteriorDirection}
    (h : (ξ.val.1 : ℝ) = (ζ.val.1 : ℝ)) : ξ = ζ := by
  apply directionCoordinateHomeomorph.injective
  exact Subtype.ext h

end LPP.Busemann
