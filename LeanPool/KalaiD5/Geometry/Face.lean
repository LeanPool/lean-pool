/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Join
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Real.Basic

/-!
# Geometric faces of polytopes, finiteness, and ranks

A face of `P` is a convex extreme subset of `P` (`IsFaceOf`); this includes `∅` and, for convex `P`,
`P` itself. Faces are geometric subsets (`Face P` is determined by its carrier). The rank is `0`
for the empty face and affine dimension plus one otherwise, defined from mathlib's
`AffineSubspace.finDim`. Finiteness of the faces of a polytope (`PolytopeSet.finite_face`) is
proved from `F = conv (S ∩ F)` for any presenting finite set `S`.

Everything here is general: no reference to the dimension-five ambient space, and no topology.
The equivalence with exposed faces and the grading of the face poset need a finite-dimensional
normed space and are separate results.
-/

@[expose] public section

open Set

namespace KalaiD5

section Defs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `P` is a polytope: the convex hull of a finite set. -/
def PolytopeSet (P : Set E) : Prop :=
  ∃ S : Finset E, P = convexHull ℝ (S : Set E)

/-- `P` is full-dimensional: its affine span is the whole space. -/
def FullDim (P : Set E) : Prop :=
  affineSpan ℝ P = ⊤

/-- `P` is centrally symmetric about `c`: the point reflection `x ↦ 2c - x` maps `P` into `P`. -/
def CentralAt (c : E) (P : Set E) : Prop :=
  ∀ x ∈ P, AffineEquiv.pointReflection ℝ c x ∈ P

/-- `F` is a (geometric) face of `P`: a convex extreme subset. Includes `∅` and, for convex `P`,
`P` itself. -/
structure IsFaceOf (F P : Set E) : Prop where
  /-- A face is convex. -/
  convex : Convex ℝ F
  /-- A face is an extreme subset: it contains both ends of any open segment of `P` it meets. -/
  isExtreme : IsExtreme ℝ P F

/-- The faces of `P`. Elements are the subsets themselves, so distinct supporting functionals
exposing the same subset give the same face. -/
structure Face (P : Set E) where
  /-- The underlying subset of a face. -/
  carrier : Set E
  /-- The underlying subset is a face of `P`. -/
  isFaceOf : IsFaceOf carrier P

namespace Face
variable {P : Set E}

instance : SetLike (Face P) E where
  coe := Face.carrier
  coe_injective := by rintro ⟨_, _⟩ ⟨_, _⟩ h; congr

/-- Faces are ordered by inclusion. -/
instance : PartialOrder (Face P) := .ofSetLike (Face P)

/-- Rank of a face: `0` for the empty face, affine dimension plus one otherwise. Built on
mathlib's `AffineSubspace.finDim`, for which `finDim ⊥ = ⊥`. -/
noncomputable def rank (F : Face P) : ℕ :=
  (affineSpan ℝ (F : Set E)).finDim.recBotCoe 0 (· + 1)

end Face

/-- `s(P)`: the number of nonempty faces of `P`, including `P` itself. A polytope has finitely many
faces (`KalaiD5.PolytopeSet.finite_face`), so this is the usual face count. -/
noncomputable def faceCount (P : Set E) : ℕ :=
  Nat.card {F : Face P // (F : Set E).Nonempty}

end Defs

section Lemmas

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-- The empty set is a face of every set. -/
theorem IsFaceOf.empty : IsFaceOf (∅ : Set E) P :=
  ⟨convex_empty, ⟨empty_subset P, fun _ _ _ _ _ hz _ ↦ hz.elim⟩⟩

/-- A convex set is a face of itself. -/
theorem IsFaceOf.self (hP : Convex ℝ P) : IsFaceOf P P :=
  ⟨hP, IsExtreme.rfl⟩

/-- A polytope is convex. -/
theorem PolytopeSet.convex (hP : PolytopeSet P) : Convex ℝ P := by
  obtain ⟨S, rfl⟩ := hP
  exact convex_convexHull ℝ _

/-- A face of `conv S` is the convex hull of the points of `S` it contains. -/
theorem IsFaceOf.eq_convexHull_inter {S : Finset E} {F : Set E}
    (hF : IsFaceOf F (convexHull ℝ (S : Set E))) : F = convexHull ℝ ((S : Set E) ∩ F) := by
  refine Subset.antisymm (fun x hxF ↦ ?_) (convexHull_min (fun _ hy ↦ hy.2) hF.convex)
  have hxP : x ∈ convexHull ℝ (S : Set E) := hF.isExtreme.subset hxF
  -- The points of `S` outside `F` have their convex hull outside `F`, since `conv S \ F` is convex.
  have hout : convexHull ℝ ((S : Set E) \ F) ⊆ convexHull ℝ (S : Set E) \ F :=
    convexHull_min (sdiff_subset_sdiff_left (subset_convexHull ℝ _))
      (hF.isExtreme.convex_sdiff (convex_convexHull ℝ _))
  rcases ((S : Set E) ∩ F).eq_empty_or_nonempty with hin | hin
  · have hS : (S : Set E) ⊆ (S : Set E) \ F := fun y hy ↦ ⟨hy, fun hyF ↦ hin.subset ⟨hy, hyF⟩⟩
    exact absurd hxF (hout (convexHull_mono hS hxP)).2
  rcases ((S : Set E) \ F).eq_empty_or_nonempty with hdiff | hdiff
  · rwa [inter_eq_left.2 (sdiff_eq_empty.1 hdiff)]
  have hx : x ∈ convexJoin ℝ (convexHull ℝ ((S : Set E) ∩ F)) (convexHull ℝ ((S : Set E) \ F)) := by
    rwa [← convexHull_union hin hdiff, inter_union_sdiff]
  obtain ⟨a, ha, b, hb, hxab⟩ := mem_convexJoin.1 hx
  have haP : a ∈ convexHull ℝ (S : Set E) := convexHull_mono inter_subset_left ha
  rw [← insert_endpoints_openSegment] at hxab
  rcases hxab with rfl | rfl | hxab
  · exact ha
  · exact absurd hxF (hout hb).2
  · exact absurd (hF.isExtreme.right_mem_of_mem_openSegment haP (hout hb).1 hxF hxab) (hout hb).2

/-- A polytope has finitely many faces: for any
presenting finite set `S`, the map `F ↦ S ∩ F` is injective. -/
theorem PolytopeSet.finite_face (hP : PolytopeSet P) : Finite (Face P) := by
  obtain ⟨S, rfl⟩ := hP
  refine Finite.of_injective
    (fun F : Face (convexHull ℝ (S : Set E)) ↦ {y : (S : Set E) | (y : E) ∈ F}) fun F G h ↦ ?_
  have hSFG : (S : Set E) ∩ F = (S : Set E) ∩ G := by
    ext x
    refine and_congr_right fun hx ↦ ?_
    exact iff_of_eq (congrArg (fun T : Set (S : Set E) ↦ (⟨x, hx⟩ : (S : Set E)) ∈ T) h)
  refine SetLike.coe_injective (show F.carrier = G.carrier from ?_)
  rw [F.isFaceOf.eq_convexHull_inter, G.isFaceOf.eq_convexHull_inter]
  exact congrArg _ hSFG

/-- A full-dimensional set is nonempty, since `affineSpan ℝ ∅ = ⊥ ≠ ⊤`. -/
theorem FullDim.nonempty (h : FullDim P) : P.Nonempty := by
  rw [not_nonempty_iff_eq_empty.not_right]
  rintro rfl
  rw [FullDim, AffineSubspace.span_empty] at h
  exact AffineSubspace.bot_ne_top ℝ E E h

namespace Face

/-- The affine dimension of a nonempty face is the rank of its direction. -/
private theorem finDim_affineSpan_eq (F : Face P) (hF : (F : Set E).Nonempty) :
    (affineSpan ℝ (F : Set E)).finDim = Module.finrank ℝ (vectorSpan ℝ (F : Set E)) := by
  rw [AffineSubspace.finDim_eq_finrank, direction_affineSpan]
  exact (affineSpan_eq_bot ℝ).not.2 hF.ne_empty

/-- The rank of a nonempty face is its affine dimension plus one. -/
theorem rank_eq_finrank_vectorSpan_add_one (F : Face P) (hF : (F : Set E).Nonempty) :
    F.rank = Module.finrank ℝ (vectorSpan ℝ (F : Set E)) + 1 := by
  rw [rank, finDim_affineSpan_eq F hF]
  rfl

/-- The rank of a nonempty face, as an element of `WithBot ℕ`, is `finDim` of its affine span
plus one. -/
theorem coe_rank_eq_finDim_add_one (F : Face P) (hF : (F : Set E).Nonempty) :
    (F.rank : WithBot ℕ) = (affineSpan ℝ (F : Set E)).finDim + 1 := by
  rw [rank_eq_finrank_vectorSpan_add_one F hF, finDim_affineSpan_eq F hF]
  rfl

/-- Only the empty face has rank `0`. -/
theorem rank_eq_zero_iff (F : Face P) : F.rank = 0 ↔ (F : Set E) = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    rw [rank_eq_finrank_vectorSpan_add_one F (not_nonempty_iff_eq_empty.not_right.2 hne)] at h
    exact Nat.succ_ne_zero _ h
  · rw [rank, h, AffineSubspace.span_empty, AffineSubspace.finDim_bot]
    rfl

/-- A face of positive rank `k + 1` is nonempty. -/
theorem nonempty_of_rank_eq_add_one (G : Face P) {k : ℕ} (hG : G.rank = k + 1) :
    (G : Set E).Nonempty :=
  not_nonempty_iff_eq_empty.not_right.2 fun h ↦ by
    rw [(rank_eq_zero_iff G).2 h] at hG
    omega

/-- A face of rank `k + 1` has affine dimension `k`: its vector span has dimension `k`. -/
theorem finrank_vectorSpan_of_rank_eq_add_one (G : Face P) {k : ℕ} (hG : G.rank = k + 1) :
    Module.finrank ℝ (vectorSpan ℝ (G : Set E)) = k := by
  have := rank_eq_finrank_vectorSpan_add_one G (nonempty_of_rank_eq_add_one G hG)
  omega

end Face

end Lemmas

end KalaiD5
