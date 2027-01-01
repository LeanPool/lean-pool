/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.Antipodes
public import LeanPool.KalaiD5.Rigidity.StressDimension

/-!
# Transport of flag numbers and of `g₂^tor` under injective affine maps

For an injective affine map `φ : E' →ᵃ[ℝ] E` and any `X : Set E'`, `F ↦ φ '' F` is an order
isomorphism `Face X ≃o Face (φ '' X)` preserving rank (`isFaceOf_image_iff_of_injective`,
`IsFaceOf.preimage_of_injective`, `Face.rank_image_of_injective`). It is a private definition here.

* `natCard_rank_image_of_injective`, `natCard_flag_pair_image_of_injective`,
  `natCard_flag_triple_image_of_injective`: the numbers of faces of a given rank, and of flags of a
  given type, are those of `X`.
* `toricG2_image_of_injective`: `g₂^tor(φ '' X) = g₂^tor(X)`; the dimension of the span is
  preserved because `φ.linear` is injective and the vertex counts of faces are preserved by
  `extremePoints_image_of_injective`.
* `natCard_flag_pair_neg`, `natCard_flag_triple_neg`, `toricG2_neg`: the instance `φ = -id`.
* `PolytopeSet.exists_injective_fullDim_preimage`: intrinsic coordinates `w ↦ w + p`.

No finite-dimensionality is assumed anywhere; no polytope hypothesis except in the last statement.
-/

@[expose] public section

open Set Module
open scoped Pointwise

namespace KalaiD5

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

/-! ### The face isomorphism -/

/-- The order isomorphism `Face X ≃o Face (φ '' X)`, `F ↦ φ '' F`, inverse `G ↦ φ ⁻¹' G`. -/
private def faceImageEquiv (φ : E' →ᵃ[ℝ] E) (hφ : Function.Injective φ) (X : Set E') :
    Face X ≃o Face (φ '' X) where
  toFun F := ⟨φ '' (F : Set E'), (isFaceOf_image_iff_of_injective φ hφ).2 F.isFaceOf⟩
  invFun G := ⟨φ ⁻¹' (G : Set E), (IsFaceOf.preimage_of_injective φ hφ G.isFaceOf).1⟩
  left_inv F := SetLike.coe_injective (hφ.preimage_image _)
  right_inv G := SetLike.coe_injective (IsFaceOf.preimage_of_injective φ hφ G.isFaceOf).2
  map_rel_iff' := by
    intro F G
    change φ '' (F : Set E') ⊆ φ '' (G : Set E') ↔ (F : Set E') ⊆ G
    exact image_subset_image_iff hφ

private theorem coe_faceImageEquiv (φ : E' →ᵃ[ℝ] E) (hφ : Function.Injective φ) (X : Set E')
    (F : Face X) : ((faceImageEquiv φ hφ X F : Face (φ '' X)) : Set E) = φ '' (F : Set E') :=
  rfl

private theorem rank_faceImageEquiv (φ : E' →ᵃ[ℝ] E) (hφ : Function.Injective φ) (X : Set E')
    (F : Face X) : (faceImageEquiv φ hφ X F).rank = F.rank :=
  Face.rank_image_of_injective φ hφ F _

/-! ### Face and flag numbers -/

section Transport

variable (φ : E' →ᵃ[ℝ] E) (hφ : Function.Injective φ) (X : Set E')

include hφ

/-- (1) An injective affine map preserves the number of faces of each rank. -/
theorem natCard_rank_image_of_injective (k : ℕ) :
    Nat.card {G : Face (φ '' X) // G.rank = k} = Nat.card {G : Face X // G.rank = k} :=
  (Nat.card_congr ((faceImageEquiv φ hφ X).toEquiv.subtypeEquiv fun F ↦ by
    rw [OrderIso.coe_toEquiv, rank_faceImageEquiv])).symm

/-- (2) An injective affine map preserves the number of flags `G₁ ≤ G₂` of each type `(a, b)`. -/
theorem natCard_flag_pair_image_of_injective (a b : ℕ) :
    Nat.card {p : Face (φ '' X) × Face (φ '' X) // p.1.rank = a ∧ p.2.rank = b ∧ p.1 ≤ p.2} =
      Nat.card {p : Face X × Face X // p.1.rank = a ∧ p.2.rank = b ∧ p.1 ≤ p.2} := by
  set e := faceImageEquiv φ hφ X
  refine (Nat.card_congr ((e.toEquiv.prodCongr e.toEquiv).subtypeEquiv fun p ↦ ?_)).symm
  change _ ↔ (e p.1).rank = a ∧ (e p.2).rank = b ∧ e p.1 ≤ e p.2
  rw [e.le_iff_le, rank_faceImageEquiv, rank_faceImageEquiv]

/-- (3) An injective affine map preserves the number of flags `G₁ ≤ G₂ ≤ G₃` of each type
`(a, b, e)`. -/
theorem natCard_flag_triple_image_of_injective (a b e : ℕ) :
    Nat.card {t : Face (φ '' X) × Face (φ '' X) × Face (φ '' X) //
        t.1.rank = a ∧ t.2.1.rank = b ∧ t.2.2.rank = e ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} =
      Nat.card {t : Face X × Face X × Face X // t.1.rank = a ∧ t.2.1.rank = b ∧
        t.2.2.rank = e ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} := by
  set f := faceImageEquiv φ hφ X
  refine (Nat.card_congr ((f.toEquiv.prodCongr (f.toEquiv.prodCongr f.toEquiv)).subtypeEquiv
    fun t ↦ ?_)).symm
  change _ ↔ (f t.1).rank = a ∧ (f t.2.1).rank = b ∧ (f t.2.2).rank = e ∧ f t.1 ≤ f t.2.1 ∧
    f t.2.1 ≤ f t.2.2
  rw [f.le_iff_le, f.le_iff_le, rank_faceImageEquiv, rank_faceImageEquiv, rank_faceImageEquiv]

/-! ### `g₂^tor` -/

/-- The finrank of the direction of the span is preserved by an injective affine map. -/
private theorem finrank_vectorSpan_image (S : Set E') :
    finrank ℝ (vectorSpan ℝ (φ '' S)) = finrank ℝ (vectorSpan ℝ S) := by
  rw [← AffineMap.map_vectorSpan]
  exact (Submodule.equivMapOfInjective φ.linear (φ.linear_injective_iff.2 hφ) _).finrank_eq.symm

/-- (4) `g₂^tor(φ '' X) = g₂^tor(X)` for an injective affine map `φ`. -/
theorem toricG2_image_of_injective : toricG2 (φ '' X) = toricG2 X := by
  have hsum : ∑ᶠ C : {C : Face (φ '' X) // C.rank = 3},
      (((extremePoints ℝ (C.val : Set E)).ncard : ℤ) - 3) =
      ∑ᶠ C : {C : Face X // C.rank = 3}, (((extremePoints ℝ (C.val : Set E')).ncard : ℤ) - 3) := by
    rw [← finsum_comp_equiv ((faceImageEquiv φ hφ X).toEquiv.subtypeEquiv fun F ↦ by
      rw [OrderIso.coe_toEquiv, rank_faceImageEquiv])]
    refine finsum_congr fun C ↦ ?_
    simp only [Equiv.subtypeEquiv_apply, OrderIso.coe_toEquiv, coe_faceImageEquiv,
      extremePoints_image_of_injective φ hφ, ncard_image_of_injective _ hφ]
  rw [toricG2, toricG2, natCard_rank_image_of_injective φ hφ X 2, finrank_vectorSpan_image φ hφ,
    extremePoints_image_of_injective φ hφ, ncard_image_of_injective _ hφ, hsum]

end Transport

/-! ### Negation -/

section Neg

variable (X : Set E)

/-- Negation as an injective affine map. -/
private noncomputable abbrev negMap : E →ᵃ[ℝ] E :=
  (LinearEquiv.neg ℝ : E ≃ₗ[ℝ] E).toAffineEquiv.toAffineMap

private theorem negMap_injective : Function.Injective (negMap (E := E)) :=
  (LinearEquiv.neg ℝ : E ≃ₗ[ℝ] E).injective

private theorem negMap_image : negMap '' X = -X := by
  ext x
  simp [negMap]

/-- (5) Negation preserves the number of flags of each type `(a, b)`. -/
theorem natCard_flag_pair_neg (a b : ℕ) :
    Nat.card {p : Face (-X) × Face (-X) // p.1.rank = a ∧ p.2.rank = b ∧ p.1 ≤ p.2} =
      Nat.card {p : Face X × Face X // p.1.rank = a ∧ p.2.rank = b ∧ p.1 ≤ p.2} := by
  rw [← negMap_image]
  exact natCard_flag_pair_image_of_injective negMap negMap_injective X a b

/-- (5) Negation preserves the number of flags of each type `(a, b, e)`. -/
theorem natCard_flag_triple_neg (a b e : ℕ) :
    Nat.card {t : Face (-X) × Face (-X) × Face (-X) //
        t.1.rank = a ∧ t.2.1.rank = b ∧ t.2.2.rank = e ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} =
      Nat.card {t : Face X × Face X × Face X // t.1.rank = a ∧ t.2.1.rank = b ∧
        t.2.2.rank = e ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} := by
  rw [← negMap_image]
  exact natCard_flag_triple_image_of_injective negMap negMap_injective X a b e

/-- (5) Negation preserves `g₂^tor`. -/
theorem toricG2_neg : toricG2 (-X) = toricG2 X := by
  rw [← negMap_image]
  exact toricG2_image_of_injective negMap negMap_injective X

end Neg

/-! ### Intrinsic coordinates -/

/-- (6) Intrinsic coordinates: a nonempty polytope `X` is the image of a full-dimensional polytope
`T ⁻¹' X` in its own direction space `vectorSpan ℝ X`, under the injective affine map
`T w = w + p` for a point `p ∈ X`. -/
theorem PolytopeSet.exists_injective_fullDim_preimage {X : Set E} (hX : PolytopeSet X)
    (hne : X.Nonempty) :
    ∃ T : vectorSpan ℝ X →ᵃ[ℝ] E, Function.Injective T ∧ T '' (T ⁻¹' X) = X ∧
      PolytopeSet (T ⁻¹' X) ∧ FullDim (T ⁻¹' X) := by
  obtain ⟨p, hp⟩ := hne
  let T : vectorSpan ℝ X →ᵃ[ℝ] E :=
    ⟨fun z ↦ (z : E) + p, (vectorSpan ℝ X).subtype, fun q v ↦ by simp [vadd_eq_add, add_assoc]⟩
  have hT : Function.Injective T := fun z w h ↦ Subtype.ext (add_right_cancel h)
  have hrange : X ⊆ range T := fun x hx ↦
    ⟨⟨x - p, vsub_mem_vectorSpan ℝ hx hp⟩, sub_add_cancel x p⟩
  have himage : T '' (T ⁻¹' X) = X := image_preimage_eq_of_subset hrange
  refine ⟨T, hT, himage, hX.preimage_of_injective T hT hrange, ?_⟩
  have h0 : (T ⁻¹' X).Nonempty := ⟨0, by
    change ((0 : vectorSpan ℝ X) : E) + p ∈ X
    rwa [Submodule.coe_zero, zero_add]⟩
  rw [FullDim, AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ h0]
  apply Submodule.map_injective_of_injective (vectorSpan ℝ X).injective_subtype
  have h := AffineMap.map_vectorSpan T (s := T ⁻¹' X)
  rw [himage] at h
  rw [Submodule.map_subtype_top]
  exact h

end KalaiD5
