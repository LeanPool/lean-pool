/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import LeanPool.LiYau.Growth.Orbit

/-! # A compact closure criterion for quotient actions -/

@[expose] public section

open Set Filter Topology Metric
namespace LiYau
noncomputable section
namespace Growth
variable {X E : Type*} [Group X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {A : X →* (E →L[ℝ] E)} {U : Submodule ℝ E}
local instance closedU (W : Submodule ℝ E) : IsClosed (W : Set E) := W.isClosed_of_finiteDimensional

/-- The representation on the quotient by a stable submodule. -/
def quotient (h : Stable A U) : X →* ((E ⧸ U) →L[ℝ] E ⧸ U) where
  toFun x :=
    (U.mapQ U (A x).toLinearMap (show U ≤ U.comap (A x).toLinearMap from h x)).toContinuousLinearMap
  map_one' := by
    ext z
    obtain ⟨v,rfl⟩ := U.mkQ_surjective z
    change U.mkQ (A 1 v) = U.mkQ v
    rw [map_one]
    rfl
  map_mul' x y := by
    ext z
    obtain ⟨v,rfl⟩ := U.mkQ_surjective z
    change U.mkQ (A (x*y) v) = U.mkQ (A x (A y v))
    rw [map_mul]
    rfl

theorem quotient_apply (h : Stable A U) (x : X) (v : E) :
    quotient h x (U.mkQ v) = U.mkQ (A x v) := rfl
theorem compact_range (b : ∀ v, ∃ C : ℝ, ∀ x : X, ‖A x v‖ ≤ C) :
    IsCompact (closure (range A)) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : ProperSpace (E →L[ℝ] E) := FiniteDimensional.proper ℝ (E →L[ℝ] E)
  obtain ⟨C,c⟩ := banach_steinhaus b
  refine (isCompact_closedBall (0 : E →L[ℝ] E) C).of_isClosed_subset isClosed_closure ?_
  apply closure_minimal _ isClosed_closedBall
  rintro _ ⟨x,rfl⟩
  simpa using c x

theorem compact_quotient (h : Stable A U) (b : ∀ v, ∃ C : ℝ, ∀ x : X, ‖U.mkQ (A x v)‖ ≤ C) :
    IsCompact (closure (range (quotient h))) := by
  apply compact_range
  intro v
  obtain ⟨w,rfl⟩ := U.mkQ_surjective v
  exact b w

end Growth
end
end LiYau
