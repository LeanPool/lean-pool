/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.Vertices

/-!
# Central symmetry and faces

Generic facts, with no central symmetry: the vector span of the vertices of a polytope is its vector
span (`PolytopeSet.vectorSpan_extremePoints`) and is `⊤` for a full-dimensional polytope; negation
maps faces of `P` to faces of `-P` (`IsFaceOf.neg`), extreme points of `P` to those of `-P`
(`extremePoints_neg`), and preserves the rank of faces (`Face.rank_eq_of_coe_eq_neg`).

For a polytope centred at `0` (`CentralAt 0 P`, i.e. `x ∈ P → -x ∈ P`): `-P = P`, negation permutes
the faces and the extreme points, and a face containing `0` (or two antipodal points) is `P` itself,
so `F ∩ -F = ∅` for every proper face and `0` is not an extreme point unless `P = {0}`.

Everything here is general: no reference to the dimension-five ambient space, and no topology.
-/

@[expose] public section

open Set Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-! ### Generic facts -/

/-- The vector span of the vertices of a polytope is its vector span. -/
theorem PolytopeSet.vectorSpan_extremePoints (hP : PolytopeSet P) :
    vectorSpan ℝ (Set.extremePoints ℝ P) = vectorSpan ℝ P := by
  conv_rhs => rw [← PolytopeSet.convexHull_extremePoints hP]
  rw [← direction_affineSpan, ← direction_affineSpan, affineSpan_convexHull]

/-- The vertices of a full-dimensional polytope span the whole space. -/
theorem PolytopeSet.vectorSpan_extremePoints_eq_top (hP : PolytopeSet P) (hfull : FullDim P) :
    vectorSpan ℝ (Set.extremePoints ℝ P) = ⊤ := by
  rw [hP.vectorSpan_extremePoints, ← direction_affineSpan, hfull, AffineSubspace.direction_top]

/-- Negation maps open segments to open segments. -/
private theorem neg_mem_openSegment_neg {a b x : E} (h : x ∈ openSegment ℝ a b) :
    -x ∈ openSegment ℝ (-a) (-b) := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := h
  exact ⟨s, t, hs, ht, hst, by module⟩

/-- Negation maps a face of `P` to a face of `-P`. -/
theorem IsFaceOf.neg {F : Set E} (hF : IsFaceOf F P) : IsFaceOf (-F) (-P) := by
  refine ⟨hF.convex.neg, neg_subset_neg.2 hF.isExtreme.subset, ?_⟩
  intro x₁ hx₁ x₂ hx₂ z hz hzo
  exact hF.isExtreme.left_mem_of_mem_openSegment (x := -x₁) (y := -x₂) (by simpa using hx₁)
    (by simpa using hx₂) (by simpa using hz) (neg_mem_openSegment_neg hzo)

/-- Negation maps extreme points of `P` to extreme points of `-P`. -/
private theorem neg_mem_extremePoints_neg {x : E} (hx : x ∈ Set.extremePoints ℝ P) :
    -x ∈ Set.extremePoints ℝ (-P) := by
  refine ⟨by simpa using hx.1, fun x₁ hx₁ x₂ hx₂ hxo ↦ ?_⟩
  have h := hx.2 (x₁ := -x₁) (x₂ := -x₂) (by simpa using hx₁) (by simpa using hx₂)
    (by simpa using neg_mem_openSegment_neg hxo)
  rw [neg_eq_iff_eq_neg] at h
  exact h

/-- Negation maps the extreme points of `P` onto those of `-P`. -/
theorem extremePoints_neg (P : Set E) : Set.extremePoints ℝ (-P) = -Set.extremePoints ℝ P := by
  refine Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · have := neg_mem_extremePoints_neg hx
    rwa [neg_neg] at this
  · simpa using neg_mem_extremePoints_neg (mem_neg.1 hx)

/-- Faces related by negation have the same rank. -/
theorem Face.rank_eq_of_coe_eq_neg {Q : Set E} {F : Face P} {G : Face Q}
    (h : (G : Set E) = -(F : Set E)) : G.rank = F.rank := by
  let f : E →ᵃ[ℝ] E := (LinearEquiv.neg ℝ : E ≃ₗ[ℝ] E).toLinearMap.toAffineMap
  have hf : Function.Injective f := neg_injective
  have hspan : affineSpan ℝ (G : Set E) = (affineSpan ℝ (F : Set E)).map f := by
    rw [AffineSubspace.map_span, h, ← Set.image_neg_eq_neg]
    rfl
  unfold Face.rank
  rw [hspan, AffineSubspace.finDim_map_of_injective hf]

/-! ### Centred central symmetry -/

namespace CentralAt

/-- A set centred at `0` contains `-x` with `x`. -/
theorem neg_mem (hc : CentralAt 0 P) {x : E} (hx : x ∈ P) : -x ∈ P := by
  simpa [AffineEquiv.pointReflection_apply, Equiv.pointReflection_apply] using hc x hx

/-- A set centred at `0` is invariant under negation. -/
theorem neg_eq (hc : CentralAt 0 P) : -P = P :=
  Subset.antisymm (fun _ hx ↦ by simpa using hc.neg_mem hx) fun x hx ↦ hc.neg_mem hx

/-- Negation maps faces of a set centred at `0` to faces of it. -/
theorem isFaceOf_neg (hc : CentralAt 0 P) {F : Set E} (hF : IsFaceOf F P) : IsFaceOf (-F) P := by
  simpa [hc.neg_eq] using hF.neg

/-- Negation permutes the extreme points of a set centred at `0`. -/
theorem neg_extremePoints (hc : CentralAt 0 P) :
    -Set.extremePoints ℝ P = Set.extremePoints ℝ P := by
  rw [← extremePoints_neg, hc.neg_eq]

/-- `0` lies in the open segment from `y ≠ 0` to `-y`. -/
private theorem zero_mem_openSegment_neg {y : E} : (0 : E) ∈ openSegment ℝ y (-y) :=
  ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp⟩

/-- A face of a set centred at `0` that contains `0` is the whole set: every `y ∈ P` lies in an open
segment from `y` to `-y` through `0`. -/
theorem eq_of_zero_mem (hc : CentralAt 0 P) {F : Set E} (hF : IsFaceOf F P) (h0 : (0 : E) ∈ F) :
    F = P := by
  refine Subset.antisymm hF.isExtreme.subset fun y hy ↦ ?_
  exact hF.isExtreme.left_mem_of_mem_openSegment hy (hc.neg_mem hy) h0 zero_mem_openSegment_neg

/-- A face of a set centred at `0` that contains two antipodal points is the whole set. -/
theorem eq_of_mem_of_neg_mem (hc : CentralAt 0 P) {F : Set E} (hF : IsFaceOf F P) {x : E}
    (hx : x ∈ F) (hx' : -x ∈ F) : F = P := by
  refine hc.eq_of_zero_mem hF ?_
  have := hF.convex hx hx' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simpa using this

/-- A proper face of a set centred at `0` is disjoint from its negative. -/
theorem inter_neg_eq_empty (hc : CentralAt 0 P) {F : Set E} (hF : IsFaceOf F P) (hFP : F ≠ P) :
    F ∩ -F = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ hFP ?_
  exact hc.eq_of_mem_of_neg_mem hF hx.1 (by simpa using hx.2)

/-- The centre of a set centred at `0` is not an extreme point unless the set is `{0}`. -/
theorem zero_notMem_extremePoints (hc : CentralAt 0 P) (hP : P ≠ {0}) :
    (0 : E) ∉ Set.extremePoints ℝ P := by
  intro h0
  refine hP (Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_iff.2 h0.1))
  exact h0.2 hy (hc.neg_mem hy) zero_mem_openSegment_neg

end CentralAt

end KalaiD5
