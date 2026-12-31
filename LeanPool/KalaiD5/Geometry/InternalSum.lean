/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.FreeSum
public import LeanPool.KalaiD5.Geometry.AffineTransport
public import LeanPool.KalaiD5.Hanner.Count

/-!
# Face counts of internal sums and free sums in complementary subspaces

If `E = V ⊕ W` (`IsCompl V W`), `A ⊆ V` and `B ⊆ W`, then the internal sum `A + B` is the image of
`A ×ˢ B` under the linear equivalence `Submodule.prodEquivOfIsCompl V W hVW : V × W ≃ₗ[ℝ] E`, and
`convexHull ℝ (A ∪ B)` is the image of the free sum of `A` and `B` (regarded as subsets of `V` and
`W`). The face counts are therefore multiplicative: `faceCount_add_of_isCompl` follows from
`faceCount_prod`, and `faceCount_convexHull_union_of_isCompl` from `faceCount_freeSum`, after
transporting along the subtype maps (`faceCount_image_of_injective`) and the linear equivalence
(`faceCount_image_affineEquiv`).

Everything here is general: no reference to the dimension-five ambient space.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A subset of a submodule is the image of its preimage under the subtype map. -/
private theorem image_subtype_preimage {V : Submodule ℝ E} {A : Set E} (hAV : A ⊆ (V : Set E)) :
    V.subtype '' (V.subtype ⁻¹' A) = A := by
  rw [Set.image_preimage_eq_inter_range]
  simpa using hAV

/-- A polytope inside a submodule is a polytope of the submodule. -/
private theorem PolytopeSet.preimage_subtype {V : Submodule ℝ E} {A : Set E} (hA : PolytopeSet A)
    (hAV : A ⊆ (V : Set E)) : PolytopeSet (V.subtype ⁻¹' A) := by
  classical
  obtain ⟨S, rfl⟩ := hA
  have hS : (S : Set E) ⊆ V := (subset_convexHull ℝ _).trans hAV
  refine ⟨S.preimage V.subtype V.injective_subtype.injOn, ?_⟩
  apply Set.image_injective.2 V.injective_subtype
  have key := LinearMap.image_convexHull V.subtype
    (((S.preimage V.subtype V.injective_subtype.injOn : Finset V)) : Set V)
  rw [image_subtype_preimage hAV, key, Finset.coe_preimage, Set.image_preimage_eq_inter_range]
  rw [show range ⇑V.subtype = (V : Set E) from Subtype.range_coe, Set.inter_eq_left.2 hS]

/-- The face count of an internal sum `A + B` of `A ⊆ V` and `B ⊆ W` in complementary subspaces is
the product of the face counts. -/
theorem faceCount_add_of_isCompl {V W : Submodule ℝ E} (hVW : IsCompl V W) {A B : Set E}
    (hAV : A ⊆ (V : Set E)) (hBW : B ⊆ (W : Set E)) :
    faceCount (A + B) = faceCount A * faceCount B := by
  set e := Submodule.prodEquivOfIsCompl V W hVW
  have hsum : A + B = e.toAffineEquiv '' ((V.subtype ⁻¹' A) ×ˢ (W.subtype ⁻¹' B)) := by
    ext z
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨(⟨a, hAV ha⟩, ⟨b, hBW hb⟩), ⟨ha, hb⟩, by simp [e]⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      exact ⟨a, ha, b, hb, by simp [e]⟩
  rw [hsum, faceCount_image_affineEquiv, faceCount_prod,
    ← faceCount_image_of_injective V.subtype.toAffineMap V.injective_subtype,
    ← faceCount_image_of_injective W.subtype.toAffineMap W.injective_subtype]
  rw [show ((V.subtype.toAffineMap : V →ᵃ[ℝ] E)) '' (V.subtype ⁻¹' A) = A from
      image_subtype_preimage hAV,
    show ((W.subtype.toAffineMap : W →ᵃ[ℝ] E)) '' (W.subtype ⁻¹' B) = B from
      image_subtype_preimage hBW]

/-- The face count of the convex hull of `A ∪ B`, for polytopes `A ⊆ V` and `B ⊆ W` in
complementary subspaces having `0` as a core point relative to `V` and `W`, is the product of the
face counts: the free sum of `A` and `B` inside `E`. -/
theorem faceCount_convexHull_union_of_isCompl [FiniteDimensional ℝ E] {V W : Submodule ℝ E}
    (hVW : IsCompl V W) {A B : Set E} (hA : PolytopeSet A) (hB : PolytopeSet B)
    (hAV : A ⊆ (V : Set E)) (hBW : B ⊆ (W : Set E))
    (hA0 : ∀ x ∈ V, ∃ t : ℝ, 0 < t ∧ t • x ∈ A)
    (hB0 : ∀ y ∈ W, ∃ t : ℝ, 0 < t ∧ t • y ∈ B) :
    faceCount (convexHull ℝ (A ∪ B)) = faceCount A * faceCount B := by
  set e := Submodule.prodEquivOfIsCompl V W hVW
  set A' := V.subtype ⁻¹' A
  set B' := W.subtype ⁻¹' B
  have hhull : convexHull ℝ (A ∪ B) =
      e.toAffineEquiv '' convexHull ℝ ((A' ×ˢ ({0} : Set W)) ∪ (({0} : Set V) ×ˢ B')) := by
    have himg : (e : V × W →ₗ[ℝ] E) '' ((A' ×ˢ ({0} : Set W)) ∪ (({0} : Set V) ×ˢ B')) = A ∪ B := by
      ext z
      constructor
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩ | ⟨ha, hb⟩, rfl⟩
        · simp only [mem_singleton_iff] at hb
          subst hb
          exact Or.inl (by simpa [e, A'] using ha)
        · simp only [mem_singleton_iff] at ha
          subst ha
          exact Or.inr (by simpa [e, B'] using hb)
      · rintro (hz | hz)
        · exact ⟨(⟨z, hAV hz⟩, 0), Or.inl ⟨hz, rfl⟩, by simp [e]⟩
        · exact ⟨(0, ⟨z, hBW hz⟩), Or.inr ⟨rfl, hz⟩, by simp [e]⟩
    have := LinearMap.image_convexHull (e : V × W →ₗ[ℝ] E)
      ((A' ×ˢ ({0} : Set W)) ∪ (({0} : Set V) ×ˢ B'))
    rw [himg] at this
    exact this.symm
  have : FiniteDimensional ℝ V := FiniteDimensional.finiteDimensional_submodule V
  have : FiniteDimensional ℝ W := FiniteDimensional.finiteDimensional_submodule W
  rw [hhull, faceCount_image_affineEquiv,
    faceCount_freeSum (hA.preimage_subtype hAV) (hB.preimage_subtype hBW)
      (fun x ↦ by
        obtain ⟨t, ht, h⟩ := hA0 x.val x.property
        exact ⟨t, ht, h⟩)
      (fun y ↦ by
        obtain ⟨t, ht, h⟩ := hB0 y.val y.property
        exact ⟨t, ht, h⟩),
    ← faceCount_image_of_injective V.subtype.toAffineMap V.injective_subtype,
    ← faceCount_image_of_injective W.subtype.toAffineMap W.injective_subtype]
  rw [show ((V.subtype.toAffineMap : V →ᵃ[ℝ] E)) '' A' = A from image_subtype_preimage hAV,
    show ((W.subtype.toAffineMap : W →ᵃ[ℝ] E)) '' B' = B from image_subtype_preimage hBW]

end KalaiD5
