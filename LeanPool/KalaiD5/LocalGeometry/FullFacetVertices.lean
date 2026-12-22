/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.FullDifference

/-!
# The vertex count of a full facet

`CentralAt.ncard_extremePoints_eq_two_mul_of_isFullFacet`: a full facet of a centrally symmetric
polytope centred at `0`, in any dimension, has half as many vertices as the polytope. It is the
case `k = 0` of `CentralAt.natCard_rank_of_isFullFacet`: the faces of `F - F` of rank `0` are
empty, and the faces of rank `1` are the vertex counts (`natCard_rank_eq_one`).
-/

@[expose] public section

open Set Module
open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- **Part (a), `k = 0`.** The polytope `X` has twice as many vertices
as any full facet `F` of it. -/
theorem CentralAt.ncard_extremePoints_eq_two_mul_of_isFullFacet [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) {F : Face X}
    (hfF : IsFullFacet F) :
    (extremePoints ℝ X).ncard = 2 * (extremePoints ℝ (F : Set E)).ncard := by
  have hFP : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have h := hc.natCard_rank_of_isFullFacet hX hfull hfF 0
  have h0 : Nat.card {Y : Face ((F : Set E) - (F : Set E)) // Y.rank = 0 ∧
      (Y : Set E).Nonempty} = 0 := by
    rw [Nat.card_eq_zero]
    left
    exact ⟨fun ⟨Y, hY, hYne⟩ ↦ hYne.ne_empty ((Face.rank_eq_zero_iff Y).1 hY)⟩
  rw [h0, hX.natCard_rank_eq_one, hFP.natCard_rank_eq_one] at h
  omega

end KalaiD5
