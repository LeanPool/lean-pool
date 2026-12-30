/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.CentralFaces
public import LeanPool.KalaiD5.Geometry.HyperplaneSection

/-!
# Sections by a hyperplane through no vertex: the face count

Let `X` be a polytope in a real vector space, `g` a linear functional and `δ ∈ ℝ`, with no vertex
of `X` on `H = {x | g x = δ}`. A nonempty face `K` of `X` is *positive* if `δ < g` on `K`,
*negative* if `g < δ` on `K`, and *crossing* if it has points on both sides.
* `PolytopeSet.natCard_crossing_eq_faceCount_inter_hyperplane`: `K ↦ K ∩ H` is a bijection from
  the crossing faces onto the nonempty faces of `X ∩ H`;
* `PolytopeSet.faceCount_eq_add_add_faceCount_inter_hyperplane` (e): `s(X) = c₊ + c₋ + s(X ∩ H)`.
  A nonempty face that is not crossing lies in a closed half-space; its vertices are vertices of
  `X`, so they lie in the open half-space, and so does the face;
* `CentralAt.inter_ker` (corollary (a)): the central section `X ∩ ker g` is centred at `0`;
* `CentralAt.faceCount_eq_two_mul_add_faceCount_inter_ker` (corollary (b)): for `X` centred at
  `0` and `δ = 0`, negation exchanges the positive and the negative faces
  (`CentralAt.isFaceOf_neg`), so `s(X) = 2 c₊ + s(X ∩ ker g)`.
-/

@[expose] public section

open Set

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E} {g : Module.Dual ℝ E} {δ : ℝ}

namespace PolytopeSet

/-- If no vertex of the polytope `X` lies on
`{g = δ}`, the faces of `X` crossing the hyperplane are as many as the nonempty faces of the
section `X ∩ {g = δ}`; the bijection is `K ↦ K ∩ {g = δ}`. -/
theorem natCard_crossing_eq_faceCount_inter_hyperplane (hX : PolytopeSet X)
    (hV : ∀ w ∈ Set.extremePoints ℝ X, g w ≠ δ) :
    Nat.card {K : Face X // (∃ x ∈ (K : Set E), g x < δ) ∧ ∃ y ∈ (K : Set E), δ < g y} =
      faceCount (X ∩ {x | g x = δ}) := by
  rw [faceCount]
  refine Nat.card_eq_of_bijective (fun K ↦ ⟨⟨(K.val : Set E) ∩ {x | g x = δ},
    K.val.isFaceOf.inter_convex (convex_hyperplane g.isLinear δ)⟩,
    inter_hyperplane_nonempty_of_convex K.val.isFaceOf.convex K.property⟩)
        ⟨fun K₁ K₂ h ↦ ?_, fun K' ↦ ?_⟩
  · have h' : (K₁.val : Set E) ∩ {x | g x = δ} = (K₂.val : Set E) ∩ {x | g x = δ} :=
      congrArg (fun K' : {K' : Face (X ∩ {x | g x = δ}) // (K' : Set E).Nonempty} ↦
        (K'.val : Set E)) h
    exact Subtype.ext (SetLike.coe_injective (subset_antisymm
      ((inter_hyperplane_subset_iff_of_forall_ne K₁.val.isFaceOf K₂.val.isFaceOf K₁.property).1
          h'.subset)
      ((inter_hyperplane_subset_iff_of_forall_ne K₂.val.isFaceOf K₁.val.isFaceOf K₂.property).1
        h'.symm.subset)))
  · obtain ⟨K, hK, hKc, hKK'⟩ :=
      hX.exists_isFaceOf_inter_hyperplane_eq_of_forall_ne hV K'.val.isFaceOf K'.property
    exact ⟨⟨⟨K, hK⟩, hKc⟩, Subtype.ext (SetLike.coe_injective hKK')⟩

/-- If no vertex of the polytope `X` lies on the hyperplane
`{g = δ}`, then `s(X) = c₊ + c₋ + s(X ∩ {g = δ})`, where `c₊` and `c₋` count the nonempty faces
of `X` on which `δ < g`, respectively `g < δ`. Every nonempty face is of exactly one of these two
kinds or crossing, and the crossing faces correspond to the nonempty faces of the section. -/
theorem faceCount_eq_add_add_faceCount_inter_hyperplane (hX : PolytopeSet X)
    (hV : ∀ w ∈ Set.extremePoints ℝ X, g w ≠ δ) :
    faceCount X = Nat.card {K : Face X // (K : Set E).Nonempty ∧ ∀ x ∈ (K : Set E), δ < g x} +
      Nat.card {K : Face X // (K : Set E).Nonempty ∧ ∀ x ∈ (K : Set E), g x < δ} +
      faceCount (X ∩ {x | g x = δ}) := by
  classical
  have := hX.finite_face
  rw [← hX.natCard_crossing_eq_faceCount_inter_hyperplane hV, add_assoc, ← Nat.card_sum,
    ← Nat.card_sum, faceCount]
  refine Nat.card_congr ((Equiv.subtypeEquivRight fun K ↦ ?_).trans
    ((subtypeOrEquiv _ _ ?_).trans (Equiv.sumCongr (Equiv.refl _) (subtypeOrEquiv _ _ ?_))))
  · -- A nonempty face that is not crossing is positive or negative.
    refine ⟨fun hne ↦ ?_, ?_⟩
    · by_cases h₁ : ∃ x ∈ (K : Set E), g x < δ
      · by_cases h₂ : ∃ y ∈ (K : Set E), δ < g y
        · exact Or.inr (Or.inr ⟨h₁, h₂⟩)
        · push Not at h₂
          exact Or.inr (Or.inl ⟨hne, K.isFaceOf.forall_lt_of_forall_le hX hV h₂⟩)
      · push Not at h₁
        exact Or.inl ⟨hne, K.isFaceOf.forall_gt_of_forall_ge hX hV h₁⟩
    · rintro (⟨hne, -⟩ | ⟨hne, -⟩ | ⟨⟨x, hx, -⟩, -⟩)
      exacts [hne, hne, ⟨x, hx⟩]
  · refine fun r hrp hrq K hK ↦ ?_
    obtain ⟨⟨x, hx⟩, hpos⟩ := hrp K hK
    rcases hrq K hK with ⟨-, hneg⟩ | ⟨⟨y, hy, hgy⟩, -⟩
    · exact absurd (hpos x hx) (hneg x hx).not_gt
    · exact absurd (hpos y hy) hgy.not_gt
  · refine fun r hrp hrq K hK ↦ ?_
    obtain ⟨-, hneg⟩ := hrp K hK
    obtain ⟨-, y, hy, hgy⟩ := hrq K hK
    exact absurd (hneg y hy) hgy.not_gt

end PolytopeSet

namespace CentralAt

/-- The section of a set centred at `0` by a hyperplane
through `0` is centred at `0`. -/
theorem inter_ker (hc : CentralAt 0 X) (g : Module.Dual ℝ E) :
    CentralAt 0 (X ∩ {x | g x = 0}) := by
  intro x hx
  have hx' : AffineEquiv.pointReflection ℝ (0 : E) x = -x := by
    simp [Equiv.pointReflection_apply]
  rw [hx']
  exact ⟨hc.neg_mem hx.1, by simp [show g x = 0 from hx.2]⟩

/-- Negation of a face of a set centred at `0`. -/
private def negFace (hc : CentralAt 0 X) (K : Face X) : Face X :=
  ⟨-(K : Set E), hc.isFaceOf_neg K.isFaceOf⟩

/-- Negation exchanges the nonempty faces on which `0 < g` and those on which `g < 0`. -/
private def posEquivNeg (hc : CentralAt 0 X) :
    {K : Face X // (K : Set E).Nonempty ∧ ∀ x ∈ (K : Set E), 0 < g x} ≃
      {K : Face X // (K : Set E).Nonempty ∧ ∀ x ∈ (K : Set E), g x < 0} where
  toFun K := ⟨negFace hc K.val, K.property.1.neg, fun x hx ↦ by
    have := K.property.2 (-x) hx
    rwa [map_neg, neg_pos] at this⟩
  invFun K := ⟨negFace hc K.val, K.property.1.neg, fun x hx ↦ by
    have := K.property.2 (-x) hx
    rwa [map_neg, neg_lt_zero] at this⟩
  left_inv K := Subtype.ext (SetLike.coe_injective (neg_neg (K.val : Set E)))
  right_inv K := Subtype.ext (SetLike.coe_injective (neg_neg (K.val : Set E)))

/-- If the polytope `X` is centred at `0` and no vertex lies
on the hyperplane `ker g`, then `s(X) = 2 c₊ + s(X ∩ ker g)`, where `c₊` counts the nonempty faces
of `X` on which `0 < g`. Negation exchanges them with the nonempty faces on which `g < 0`. -/
theorem faceCount_eq_two_mul_add_faceCount_inter_ker (hX : PolytopeSet X) (hc : CentralAt 0 X)
    (hV : ∀ w ∈ Set.extremePoints ℝ X, g w ≠ 0) :
    faceCount X =
      2 * Nat.card {K : Face X // (K : Set E).Nonempty ∧ ∀ x ∈ (K : Set E), 0 < g x} +
        faceCount (X ∩ {x | g x = 0}) := by
  rw [hX.faceCount_eq_add_add_faceCount_inter_hyperplane hV, two_mul,
    Nat.card_congr (posEquivNeg hc).symm]

end CentralAt

end KalaiD5
