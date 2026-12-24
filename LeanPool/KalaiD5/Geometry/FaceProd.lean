/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Algebra.CharP.Invertible
public import LeanPool.KalaiD5.Geometry.Face

/-!
# Faces of products

A nonempty face of `A × B` is uniquely a product of nonempty faces of its factors, so
`s(A × B) = s(A) s(B)`. For arbitrary subsets `P ⊆ E`, `Q ⊆ E'` of real vector spaces, the faces
of `P ×ˢ Q` are the products of faces (`IsFaceOf.prod`), projecting a face of the product gives a
face of each factor (`IsFaceOf.fst_image`, `IsFaceOf.snd_image`), and every face is the product of
its projections (`IsFaceOf.eq_prod`, `IsFaceOf.eq_prod_of_nonempty`). Hence `faceCount_prod` is
proved by an explicit bijection between nonempty faces of `P ×ˢ Q` and pairs of nonempty faces; no
finiteness is needed. Products of polytopes are polytopes (`PolytopeSet.prod`).

Everything here is general: no reference to the dimension-five ambient space.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
  {P F : Set E} {Q G : Set E'}

/-- A product of faces is a face of the product. -/
theorem IsFaceOf.prod (hF : IsFaceOf F P) (hG : IsFaceOf G Q) : IsFaceOf (F ×ˢ G) (P ×ˢ Q) := by
  refine ⟨hF.convex.prod hG.convex, prod_mono hF.isExtreme.subset hG.isExtreme.subset, ?_⟩
  rintro ⟨x₁, x₂⟩ hx ⟨y₁, y₂⟩ hy ⟨z₁, z₂⟩ hz hzxy
  obtain ⟨h₁, h₂⟩ := Prod.openSegment_subset (𝕜 := ℝ) _ _ hzxy
  exact ⟨hF.isExtreme.left_mem_of_mem_openSegment hx.1 hy.1 hz.1 h₁,
    hG.isExtreme.left_mem_of_mem_openSegment hx.2 hy.2 hz.2 h₂⟩

/-- The first projection of a face of a product is a face of the first factor. -/
theorem IsFaceOf.fst_image {H : Set (E × E')} (hH : IsFaceOf H (P ×ˢ Q)) :
    IsFaceOf (Prod.fst '' H) P := by
  refine ⟨hH.convex.linear_image (LinearMap.fst ℝ E E'), ?_, ?_⟩
  · rintro _ ⟨h, hh, rfl⟩
    exact (hH.isExtreme.subset hh).1
  rintro x hx y hy _ ⟨h, hh, rfl⟩ ⟨a, b, ha, hb, hab, hxy⟩
  have hhQ : h.2 ∈ Q := (hH.isExtreme.subset hh).2
  refine ⟨_, hH.isExtreme.left_mem_of_mem_openSegment (x := (x, h.2)) (y := (y, h.2))
    ⟨hx, hhQ⟩ ⟨hy, hhQ⟩ hh ⟨a, b, ha, hb, hab, Prod.ext hxy ?_⟩, rfl⟩
  simp [← add_smul, hab]

/-- The second projection of a face of a product is a face of the second factor. -/
theorem IsFaceOf.snd_image {H : Set (E × E')} (hH : IsFaceOf H (P ×ˢ Q)) :
    IsFaceOf (Prod.snd '' H) Q := by
  refine ⟨hH.convex.linear_image (LinearMap.snd ℝ E E'), ?_, ?_⟩
  · rintro _ ⟨h, hh, rfl⟩
    exact (hH.isExtreme.subset hh).2
  rintro x hx y hy _ ⟨h, hh, rfl⟩ ⟨a, b, ha, hb, hab, hxy⟩
  have hhP : h.1 ∈ P := (hH.isExtreme.subset hh).1
  refine ⟨_, hH.isExtreme.left_mem_of_mem_openSegment (x := (h.1, x)) (y := (h.1, y))
    ⟨hhP, hx⟩ ⟨hhP, hy⟩ hh ⟨a, b, ha, hb, hab, Prod.ext ?_ hxy⟩, rfl⟩
  simp [← add_smul, hab]

/-- A face of a product is the product of its two projections. -/
theorem IsFaceOf.eq_prod {H : Set (E × E')} (hH : IsFaceOf H (P ×ˢ Q)) :
    H = (Prod.fst '' H) ×ˢ (Prod.snd '' H) := by
  refine Subset.antisymm (fun h hh ↦ ⟨⟨h, hh, rfl⟩, ⟨h, hh, rfl⟩⟩) ?_
  rintro ⟨a, b⟩ ⟨⟨⟨a₁, b₁⟩, h₁, ha⟩, ⟨⟨a₂, b₂⟩, h₂, hb⟩⟩
  obtain rfl : a₁ = a := ha
  obtain rfl : b₂ = b := hb
  -- The corners `(a₁, b₂)` and `(a₂, b₁)` lie in `P ×ˢ Q`; their midpoint is that of `h₁, h₂ ∈ H`.
  have h₁P := hH.isExtreme.subset h₁
  have h₂P := hH.isExtreme.subset h₂
  have hmid : midpoint ℝ (a₁, b₁) (a₂, b₂) = midpoint ℝ (a₁, b₂) (a₂, b₁) := by
    ext <;> simp [midpoint_eq_smul_add, add_comm]
  refine hH.isExtreme.left_mem_of_mem_openSegment (x := (a₁, b₂)) (y := (a₂, b₁))
    ⟨h₁P.1, h₂P.2⟩ ⟨h₂P.1, h₁P.2⟩ (z := midpoint ℝ (a₁, b₁) (a₂, b₂))
    (hH.convex.midpoint_mem h₁ h₂) ?_
  rw [hmid]
  exact midpoint_mem_openSegment _ _

/-- A nonempty face of a product is the product of its two projections (a special case of
`IsFaceOf.eq_prod`, which needs no nonemptiness). -/
theorem IsFaceOf.eq_prod_of_nonempty {H : Set (E × E')} (hH : IsFaceOf H (P ×ˢ Q))
    (_hne : H.Nonempty) : H = (Prod.fst '' H) ×ˢ (Prod.snd '' H) :=
  hH.eq_prod

/-- The bijection between nonempty faces of `P ×ˢ Q` and pairs of nonempty faces of `P` and `Q`:
a pair `(F, G)` goes to `F ×ˢ G`, and a face `H` to its two projections. -/
def nonemptyFaceProdEquiv (P : Set E) (Q : Set E') :
    {H : Face (P ×ˢ Q) // (H : Set (E × E')).Nonempty} ≃
      {F : Face P // (F : Set E).Nonempty} × {G : Face Q // (G : Set E').Nonempty} where
  toFun H := (⟨⟨_, H.val.isFaceOf.fst_image⟩, H.property.image _⟩,
    ⟨⟨_, H.val.isFaceOf.snd_image⟩, H.property.image _⟩)
  invFun FG := ⟨⟨_, FG.fst.val.isFaceOf.prod FG.snd.val.isFaceOf⟩,
    FG.fst.property.prod FG.snd.property⟩
  left_inv H := Subtype.ext <| SetLike.coe_injective <| H.val.isFaceOf.eq_prod.symm
  right_inv FG := Prod.ext
    (Subtype.ext <| SetLike.coe_injective <| fst_image_prod _ FG.snd.property)
    (Subtype.ext <| SetLike.coe_injective <| snd_image_prod FG.fst.property _)

/-- The face count is multiplicative on products:
`s(P × Q) = s(P) s(Q)`. No finiteness hypothesis is needed. -/
theorem faceCount_prod (P : Set E) (Q : Set E') :
    faceCount (P ×ˢ Q) = faceCount P * faceCount Q := by
  rw [faceCount, faceCount, faceCount, ← Nat.card_prod]
  exact Nat.card_congr (nonemptyFaceProdEquiv P Q)

/-- A product of polytopes is a polytope. -/
theorem PolytopeSet.prod (hP : PolytopeSet P) (hQ : PolytopeSet Q) : PolytopeSet (P ×ˢ Q) := by
  obtain ⟨S, rfl⟩ := hP
  obtain ⟨T, rfl⟩ := hQ
  exact ⟨S ×ˢ T, by rw [Finset.coe_product, convexHull_prod]⟩

end KalaiD5
