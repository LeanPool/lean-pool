/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/

/- Lean Pool moved this file from lean-hadwiger and ported it to its pinned Mathlib. -/
module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.TypeStar

/-!
# Definitions for the main statements

These definitions depend only on Mathlib. The comparison targets share them
with the proof library so that the meanings of the quantities are fixed by a
single statement surface.
-/

open Set
open scoped ENat ENNReal NNReal Pointwise

namespace Hadwiger

public section

section Covering

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The infimum of the cardinalities of covers by translates of a common proper dilate. -/
@[expose]
noncomputable def homotheticCoveringNumber (K : ConvexBody E) : ℕ∞ :=
  ⨅ (r : Ioo (0 : ℝ) 1) (C : Set E)
    (_ : (K : Set E) ⊆ C + ((r : ℝ) • (K : Set E))), C.encard

/-- A positive step along the unit direction `u` takes `x` into the interior of `K`. -/
@[expose]
def Illuminates (K : ConvexBody E) (u : Metric.sphere (0 : E) 1) (x : E) : Prop :=
  ∃ t : ℝ, 0 < t ∧ x + t • (u : E) ∈ interior (K : Set E)

/-- The illuminating directions at each boundary point carry at least one unit of weight. -/
@[expose]
def IsFractionalIllumination (K : ConvexBody E) (S : Finset (Metric.sphere (0 : E) 1))
    (w : Metric.sphere (0 : E) 1 → ℝ≥0) : Prop := by
  classical
  exact ∀ x ∈ frontier (K : Set E),
    1 ≤ ∑ u ∈ S.filter (fun u => Illuminates K u x), w u

/-- The infimum of the weights of finite fractional illuminations. -/
@[expose]
noncomputable def fractionalIlluminationNumber (K : ConvexBody E) : ℝ≥0∞ :=
  sInf {m | ∃ S w, IsFractionalIllumination K S w ∧ m = (∑ u ∈ S, (w u : ℝ≥0∞))}

end Covering

private noncomputable def coordinates (d : ℕ) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ)

/-- The closed coordinate cube of radius one. -/
noncomputable def unitCube (d : ℕ) : ConvexBody (EuclideanSpace ℝ (Fin d)) where
  carrier := (coordinates d).symm '' Icc (-1) 1
  convex' := (convex_Icc _ _).linear_image (coordinates d).symm.toLinearMap
  isCompact' := isCompact_Icc.image (coordinates d).symm.continuous
  nonempty' := ⟨0, 0, by constructor <;> intro i <;> norm_num, map_zero _⟩

/-- The cube is the pullback of the coordinate box under the Euclidean coordinate map. -/
theorem coe_unitCube (d : ℕ) :
    (unitCube d : Set (EuclideanSpace ℝ (Fin d))) =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm '' Icc (-1) 1 := by
  unfold unitCube coordinates
  rfl

/-- Coordinate membership in the closed cube. -/
theorem mem_unitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i, -1 ≤ x i ∧ x i ≤ 1 := by
  change x ∈ (coordinates d).symm '' Icc (-1) 1 ↔ _
  rw [← (coordinates d).symm_apply_apply x, (coordinates d).symm.injective.mem_set_image]
  change ((∀ i, -1 ≤ x i) ∧ (∀ i, x i ≤ 1)) ↔ _
  exact forall_and.symm

/-- An invertible affine image of the coordinate cube. -/
@[expose]
def IsParallelotope {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
    f '' (unitCube d : Set (EuclideanSpace ℝ (Fin d))) = (K : Set (EuclideanSpace ℝ (Fin d)))

/-- The supremum over full-dimensional convex bodies in the indicated dimension. -/
@[expose]
noncomputable def worstCaseCoveringNumber (d : ℕ) : ℕ∞ :=
  ⨆ K : {K : ConvexBody (EuclideanSpace ℝ (Fin d)) //
    (interior (K : Set (EuclideanSpace ℝ (Fin d)))).Nonempty},
    homotheticCoveringNumber K.val

end

end Hadwiger
