/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.Edge
public import LeanPool.KalaiD5.Geometry.Face

/-!
# Affine transport of faces

An affine equivalence `e : E ≃ᵃ[ℝ] E'` carries the faces of `P` bijectively and monotonically onto
the faces of `e '' P` (`isFaceOf_image_iff`, `Face.mapAffineEquiv`), preserving rank
(`Face.rank_mapAffineEquiv`, from mathlib's `AffineSubspace.map_span` and
`AffineSubspace.finDim_map_of_injective`) and therefore the face count
(`faceCount_image_affineEquiv`). Affine images of polytopes are polytopes (`PolytopeSet.image`) and
affine equivalences preserve full dimension (`FullDim.image`).

For an *injective* affine map `φ : E' →ᵃ[ℝ] E` that need not be surjective, faces and extreme points
still correspond (`isFaceOf_image_iff_of_injective`, `extremePoints_image_of_injective`), every
face of `φ '' P` is the image of a face of `P` (`IsFaceOf.preimage_of_injective`), and ranks and
edges are preserved (`Face.rank_image_of_injective`, `isEdge_image_iff_of_injective`).

Everything here is general: no reference to the dimension-five ambient space, and no topology.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
  {P F : Set E}

/-- An affine equivalence maps faces of `P` to faces of `e '' P`. -/
theorem IsFaceOf.image (e : E ≃ᵃ[ℝ] E') (hF : IsFaceOf F P) : IsFaceOf (e '' F) (e '' P) := by
  refine ⟨hF.convex.affine_image e.toAffineMap, image_mono hF.isExtreme.subset, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hzxy
  have hzxy' : e z ∈ e.toAffineMap '' openSegment ℝ x y := by
    rw [image_openSegment]; exact hzxy
  obtain ⟨w, hw, hwz⟩ := hzxy'
  obtain rfl : w = z := e.injective hwz
  exact ⟨x, hF.isExtreme.left_mem_of_mem_openSegment hx hy hz hw, rfl⟩

/-- Faces correspond under an affine equivalence. -/
theorem isFaceOf_image_iff (e : E ≃ᵃ[ℝ] E') :
    IsFaceOf (e '' F) (e '' P) ↔ IsFaceOf F P := by
  refine ⟨fun h ↦ ?_, IsFaceOf.image e⟩
  simpa [← e.image_symm, image_image] using h.image e.symm

/-- An injective affine map carries open segments of `E'` onto open segments of the image, and
reflects membership: `φ x ∈ openSegment (φ x₁) (φ x₂)` iff `x ∈ openSegment x₁ x₂`. -/
theorem mem_openSegment_map_iff_of_injective (φ : E' →ᵃ[ℝ] E) (hφ : Function.Injective φ)
    {x x₁ x₂ : E'} : φ x ∈ openSegment ℝ (φ x₁) (φ x₂) ↔ x ∈ openSegment ℝ x₁ x₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : φ x ∈ φ '' openSegment ℝ x₁ x₂ := by rw [image_openSegment]; exact h
    obtain ⟨w, hw, hwx⟩ := h'
    obtain rfl := hφ hwx
    exact hw
  · have h' : φ x ∈ φ '' openSegment ℝ x₁ x₂ := ⟨x, h, rfl⟩
    rwa [image_openSegment] at h'

/-- Faces correspond under an injective affine map:
`φ '' F` is a face of `φ '' P` iff `F` is a face of `P`. -/
theorem isFaceOf_image_iff_of_injective (φ : E' →ᵃ[ℝ] E) (hφ : Function.Injective φ)
    {F P : Set E'} : IsFaceOf (φ '' F) (φ '' P) ↔ IsFaceOf F P := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · have := h.convex.affine_preimage φ
      rwa [hφ.preimage_image] at this
    · exact (image_subset_image_iff hφ).1 h.isExtreme.subset
    · intro x₁ hx₁ x₂ hx₂ x hxF hx
      have := h.isExtreme.left_mem_of_mem_openSegment (mem_image_of_mem φ hx₁)
        (mem_image_of_mem φ hx₂) (mem_image_of_mem φ hxF)
        ((mem_openSegment_map_iff_of_injective φ hφ).2 hx)
      exact hφ.mem_set_image.1 this
  · refine ⟨h.convex.affine_image φ, image_mono h.isExtreme.subset, ?_⟩
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ _ ⟨x, hxF, rfl⟩ hx
    exact mem_image_of_mem φ (h.isExtreme.left_mem_of_mem_openSegment hx₁ hx₂ hxF
      ((mem_openSegment_map_iff_of_injective φ hφ).1 hx))

/-- An injective affine map carries extreme points of `P` exactly onto extreme points of `φ '' P`.
-/
theorem extremePoints_image_of_injective (φ : E' →ᵃ[ℝ] E) (hφ : Function.Injective φ)
    (P : Set E') : Set.extremePoints ℝ (φ '' P) = φ '' Set.extremePoints ℝ P := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    refine ⟨x, ⟨hx, fun x₁ hx₁ x₂ hx₂ hxs ↦ ?_⟩, rfl⟩
    have := h (mem_image_of_mem φ hx₁) (mem_image_of_mem φ hx₂)
      ((mem_openSegment_map_iff_of_injective φ hφ).2 hxs)
    exact hφ this
  · rintro ⟨x, ⟨hx, h⟩, rfl⟩
    refine ⟨mem_image_of_mem φ hx, ?_⟩
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hxs
    rw [h hx₁ hx₂ ((mem_openSegment_map_iff_of_injective φ hφ).1 hxs)]

/-- Every face of `φ '' P` is the image of a face of `P`, namely of its preimage. -/
theorem IsFaceOf.preimage_of_injective (φ : E' →ᵃ[ℝ] E) (hφ : Function.Injective φ)
    {P : Set E'} {G : Set E} (hG : IsFaceOf G (φ '' P)) :
    IsFaceOf (φ ⁻¹' G) P ∧ φ '' (φ ⁻¹' G) = G := by
  have h : φ '' (φ ⁻¹' G) = G := image_preimage_eq_of_subset (hG.isExtreme.subset.trans
    (image_subset_range _ _))
  exact ⟨(isFaceOf_image_iff_of_injective φ hφ).1 (by rw [h]; exact hG), h⟩

namespace Face
variable {P F : Set E}

/-- The face lattice of `P` is order-isomorphic to that of `e '' P`, via `F ↦ e '' F`, for an
affine equivalence `e`. -/
def mapAffineEquiv (e : E ≃ᵃ[ℝ] E') : Face P ≃o Face (e '' P) where
  toFun F := ⟨e '' F, (isFaceOf_image_iff e).2 F.isFaceOf⟩
  invFun G := ⟨e ⁻¹' G, (isFaceOf_image_iff e).1 (by
    rw [image_preimage_eq _ e.surjective]
    exact G.isFaceOf)⟩
  left_inv F := SetLike.coe_injective (preimage_image_eq _ e.injective)
  right_inv G := SetLike.coe_injective (image_preimage_eq _ e.surjective)
  map_rel_iff' := by
    intro F G
    change e '' (F : Set E) ⊆ e '' (G : Set E) ↔ (F : Set E) ⊆ G
    exact image_subset_image_iff e.injective

/-- The underlying set of the transported face is the image `e '' F`. -/
@[simp]
theorem coe_mapAffineEquiv (e : E ≃ᵃ[ℝ] E') (F : Face P) :
    ((Face.mapAffineEquiv e F : Face (e '' P)) : Set E') = e '' F :=
  rfl

/-- Transport along an affine equivalence preserves the rank of a face. -/
theorem rank_mapAffineEquiv (e : E ≃ᵃ[ℝ] E') (F : Face P) :
    (Face.mapAffineEquiv e F).rank = F.rank := by
  have h : affineSpan ℝ (e '' (F : Set E)) = (affineSpan ℝ (F : Set E)).map e.toAffineMap := by
    rw [AffineSubspace.map_span]; rfl
  rw [rank, rank, coe_mapAffineEquiv, h, AffineSubspace.finDim_map_of_injective e.injective]

/-- An injective affine map preserves the rank of a face. -/
theorem rank_image_of_injective {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    (φ : E →ᵃ[ℝ] E') (hφ : Function.Injective φ) {P : Set E} (F : Face P)
    (h : IsFaceOf (φ '' (F : Set E)) (φ '' P)) :
    (⟨φ '' (F : Set E), h⟩ : Face (φ '' P)).rank = F.rank := by
  have h' : affineSpan ℝ (φ '' (F : Set E)) = (affineSpan ℝ (F : Set E)).map φ := by
    rw [AffineSubspace.map_span]
  have h'' : (⟨φ '' (F : Set E), h⟩ : Face (φ '' P)).rank =
      (affineSpan ℝ (φ '' (F : Set E))).finDim.recBotCoe 0 (· + 1) := rfl
  rw [h'', h', AffineSubspace.finDim_map_of_injective hφ]
  rfl

end Face

/-- Edges correspond under an injective affine map: `[φ x, φ y]` is an edge of `φ '' P` iff
`[x, y]` is an edge of `P`. -/
theorem isEdge_image_iff_of_injective (φ : E' →ᵃ[ℝ] E) (hφ : Function.Injective φ)
    {P : Set E'} {x y : E'} : IsEdge (φ '' P) (φ x) (φ y) ↔ IsEdge P x y := by
  have hseg : φ '' segment ℝ x y = segment ℝ (φ x) (φ y) := image_segment ℝ φ x y
  refine ⟨fun ⟨G, hG2, hG⟩ ↦ ?_, fun ⟨G, hG2, hG⟩ ↦ ?_⟩
  · obtain ⟨hG0, hGe⟩ := IsFaceOf.preimage_of_injective φ hφ G.isFaceOf
    refine ⟨⟨φ ⁻¹' G, hG0⟩, ?_, ?_⟩
    · rw [← hG2, ← Face.rank_image_of_injective φ hφ ⟨φ ⁻¹' G, hG0⟩
        (by
          change IsFaceOf (φ '' (φ ⁻¹' G.carrier)) _
          rw [hGe]; exact G.isFaceOf)]
      congr 1
      exact SetLike.coe_injective hGe
    · change φ ⁻¹' (G : Set E) = _
      rw [hG, ← hseg, hφ.preimage_image]
  · refine ⟨⟨φ '' G, (isFaceOf_image_iff_of_injective φ hφ).2 G.isFaceOf⟩, ?_, ?_⟩
    · rw [← hG2]; exact Face.rank_image_of_injective φ hφ G _
    · change φ '' (G : Set E') = _
      rw [hG, hseg]

/-- The face count is invariant under affine equivalences. -/
theorem faceCount_image_affineEquiv (e : E ≃ᵃ[ℝ] E') (P : Set E) :
    faceCount (e '' P) = faceCount P := by
  rw [faceCount, faceCount]
  refine (Nat.card_congr ((Face.mapAffineEquiv e (P := P)).toEquiv.subtypeEquiv fun F ↦ ?_)).symm
  simp [Face.coe_mapAffineEquiv]

/-- An affine image of a polytope is a polytope. -/
theorem PolytopeSet.image (f : E →ᵃ[ℝ] E') (hP : PolytopeSet P) : PolytopeSet (f '' P) := by
  classical
  obtain ⟨S, rfl⟩ := hP
  exact ⟨S.image f, by rw [AffineMap.image_convexHull, Finset.coe_image]⟩

/-- Affine equivalences preserve full dimension. -/
theorem FullDim.image (e : E ≃ᵃ[ℝ] E') (h : FullDim P) : FullDim (e '' P) := by
  rw [FullDim] at h ⊢
  exact AffineMap.span_eq_top_of_surjective e.toAffineMap e.surjective h

end KalaiD5
