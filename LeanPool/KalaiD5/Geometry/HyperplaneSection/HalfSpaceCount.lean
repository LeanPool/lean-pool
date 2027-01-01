/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.HyperplaneSection.HalfSpace

/-!
# Halfspace pieces without new vertices: counting faces, no crossing edge

Let `X` be a polytope, `g` a linear functional and `δ ∈ ℝ`, with `h0` saying that the section has
no new vertices: `X ∩ {g = δ} = conv (V(X) ∩ {g = δ})`. A set is *above* `{g = δ}` if it has a point
with `δ < g`.
* `PolytopeSet.natCard_rank_inter_halfSpace` (d): for every `k`, the number of faces of rank `k`
  of `X ∩ {δ ≤ g}` is the number of faces of `X` of rank `k` above `{g = δ}` plus the number of
  faces of rank `k` of `X ∩ {g = δ}`. A face of `X ∩ {δ ≤ g}` is either contained in `{g = δ}`,
  hence a face of the section, or above `{g = δ}`, hence `K ∩ {δ ≤ g}` for exactly one face `K`
  of `X` above `{g = δ}` ((b), (c)); ranks are preserved;
* `PolytopeSet.natCard_rank_mem_inter_halfSpace` (d): the same for the faces containing a given
  point `y` with `δ ≤ g y`, since `y ∈ K ↔ y ∈ K ∩ {δ ≤ g}`;
* `PolytopeSet.not_crossing_of_isEdge` (e): no edge `[w, u]` of `X` has `g u < δ < g w`. Such an
  edge meets `{g = δ}` in a nonempty face of the section `conv (V(X) ∩ {g = δ})`; a vertex of that
  face is a vertex of `X` on `{g = δ}` lying in the segment `[w, u]`, so it is `w` or `u`.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E} {g : Module.Dual ℝ E} {δ : ℝ}

namespace PolytopeSet

/-- The counting identity with a predicate `φ` on the underlying
sets: it is `Q ↦ ` the trace on `{δ ≤ g}` on the faces above `{g = δ}` and the inclusion on the
faces of the section, a bijection from the disjoint union onto the faces of `X ∩ {δ ≤ g}`. -/
private theorem natCard_rank_inter_halfSpace_aux (hX : PolytopeSet X)
    (h0 : X ∩ {x | g x = δ} = convexHull ℝ (extremePoints ℝ X ∩ {x | g x = δ})) (k : ℕ)
    (φ : Set E → Prop) :
    Nat.card {Q : Face (X ∩ {x | δ ≤ g x}) // Q.rank = k ∧ φ Q} =
      Nat.card {K : Face X // K.rank = k ∧ (∃ y ∈ (K : Set E), δ < g y) ∧
          φ ((K : Set E) ∩ {x | δ ≤ g x})} +
        Nat.card {Q : Face (X ∩ {x | g x = δ}) // Q.rank = k ∧ φ Q} := by
  have hXp := hX.polytopeSet_inter_halfSpace h0
  have hsec := isFaceOf_inter_hyperplane_inter_halfSpace (g := g) (δ := δ) hX.convex
  have hX0 : PolytopeSet (X ∩ {x | g x = δ}) := hsec.polytopeSet hXp
  have := hX.finite_face
  have := hXp.finite_face
  have := hX0.finite_face
  have hH : Convex ℝ {x : E | δ ≤ g x} := convex_halfSpace_ge g.isLinear δ
  rw [← Nat.card_sum]
  refine (Nat.card_eq_of_bijective
    (fun c ↦ match c with
      | .inl ⟨K, hk, hup, hφ⟩ =>
        (⟨⟨(K : Set E) ∩ {x | δ ≤ g x}, K.isFaceOf.inter_convex hH⟩,
          (Face.rank_inter_halfSpace K _ hup rfl).trans hk, hφ⟩ :
            {Q : Face (X ∩ {x | δ ≤ g x}) // Q.rank = k ∧ φ Q})
      | .inr ⟨Q, hk, hφ⟩ =>
        ⟨⟨(Q : Set E), (isFaceOf_inter_halfSpace_iff_of_subset hX.convex
          fun x hx ↦ (Q.isFaceOf.isExtreme.subset hx).2).2 Q.isFaceOf⟩, hk, hφ⟩) ?_).symm
  -- a face of the section is not the trace of a face above `{g = δ}`
  have hmix : ∀ (K : Face X) (Q : Face (X ∩ {x | g x = δ})), (∃ y ∈ (K : Set E), δ < g y) →
      (K : Set E) ∩ {x | δ ≤ g x} ≠ (Q : Set E) := by
    rintro K Q ⟨y, hy, hgy⟩ h
    have : y ∈ (Q : Set E) := h ▸ ⟨hy, hgy.le⟩
    exact hgy.ne' (Q.isFaceOf.isExtreme.subset this).2
  have hcoe : ∀ {a b : {Q : Face (X ∩ {x | δ ≤ g x}) // Q.rank = k ∧ φ Q}}, a = b →
      (a.val : Set E) = b.val := fun h ↦ by rw [h]
  constructor
  · rintro (⟨K₁, hk₁, hup₁, hφ₁⟩ | ⟨Q₁, hk₁, hφ₁⟩) (⟨K₂, hk₂, hup₂, hφ₂⟩ | ⟨Q₂, hk₂, hφ₂⟩) h
    · have := K₁.isFaceOf.eq_of_inter_halfSpace_eq K₂.isFaceOf hup₁ (hcoe h)
      exact congrArg Sum.inl (Subtype.ext (SetLike.coe_injective this))
    · exact (hmix K₁ Q₂ hup₁ (hcoe h)).elim
    · exact (hmix K₂ Q₁ hup₂ (hcoe h).symm).elim
    · exact congrArg Sum.inr (Subtype.ext (SetLike.coe_injective (hcoe h)))
  · rintro ⟨Q, hk, hφ⟩
    by_cases hup : ∃ y ∈ (Q : Set E), δ < g y
    · obtain ⟨K, hK, hKup, hKQ⟩ := hX.exists_isFaceOf_inter_halfSpace_eq h0 Q.isFaceOf hup
      have hrk := Face.rank_inter_halfSpace ⟨K, hK⟩ Q hKup hKQ.symm
      exact ⟨.inl ⟨⟨K, hK⟩, hrk.symm.trans hk, hKup, hKQ ▸ hφ⟩,
        Subtype.ext (SetLike.coe_injective hKQ)⟩
    · push Not at hup
      exact ⟨.inr ⟨⟨Q, (isFaceOf_inter_halfSpace_iff_of_subset hX.convex fun x hx ↦
        le_antisymm (hup x hx) (Q.isFaceOf.isExtreme.subset hx).2).1 Q.isFaceOf⟩, hk, hφ⟩, rfl⟩

/-- If the section `X ∩ {g = δ}` of the polytope `X` has no vertices
other than vertices of `X`, then for every `k` the faces of rank `k` of `X ∩ {δ ≤ g}` are counted by
the faces of `X` of rank `k` above `{g = δ}` plus the faces of rank `k` of `X ∩ {g = δ}`. -/
theorem natCard_rank_inter_halfSpace (hX : PolytopeSet X)
    (h0 : X ∩ {x | g x = δ} = convexHull ℝ (extremePoints ℝ X ∩ {x | g x = δ})) (k : ℕ) :
    Nat.card {Q : Face (X ∩ {x | δ ≤ g x}) // Q.rank = k} =
      Nat.card {K : Face X // K.rank = k ∧ ∃ y ∈ (K : Set E), δ < g y} +
        Nat.card {Q : Face (X ∩ {x | g x = δ}) // Q.rank = k} := by
  have := natCard_rank_inter_halfSpace_aux hX h0 k fun _ ↦ True
  simpa only [and_true] using this

/-- For the faces through a point `y` of `{δ ≤ g}`: the faces of rank
`k` of `X ∩ {δ ≤ g}` containing `y` are counted by the faces of `X` of rank `k` above `{g = δ}`
containing `y` plus the faces of rank `k` of `X ∩ {g = δ}` containing `y`. -/
theorem natCard_rank_mem_inter_halfSpace (hX : PolytopeSet X)
    (h0 : X ∩ {x | g x = δ} = convexHull ℝ (extremePoints ℝ X ∩ {x | g x = δ})) {y : E}
    (hy : δ ≤ g y) (k : ℕ) :
    Nat.card {Q : Face (X ∩ {x | δ ≤ g x}) // Q.rank = k ∧ y ∈ (Q : Set E)} =
      Nat.card {K : Face X // K.rank = k ∧ (∃ z ∈ (K : Set E), δ < g z) ∧ y ∈ (K : Set E)} +
        Nat.card {Q : Face (X ∩ {x | g x = δ}) // Q.rank = k ∧ y ∈ (Q : Set E)} := by
  have := natCard_rank_inter_halfSpace_aux hX h0 k (y ∈ ·)
  rw [this]
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquivRight fun K ↦ ?_)
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hy⟩⟩

/-- No crossing edge: if the section `X ∩ {g = δ}` of the polytope
`X` has no vertices other than vertices of `X`, no edge `[w, u]` of `X` has `g u < δ < g w`. -/
theorem not_crossing_of_isEdge (hX : PolytopeSet X)
    (h0 : X ∩ {x | g x = δ} = convexHull ℝ (extremePoints ℝ X ∩ {x | g x = δ})) {w u : E}
    (hwu : IsEdge X w u) : ¬ (g u < δ ∧ δ < g w) := by
  rintro ⟨hu, hw⟩
  obtain ⟨-, hface⟩ := isEdge_iff_isFaceOf_segment.1 hwu
  have hX0 : PolytopeSet (X ∩ {x | g x = δ}) :=
    ⟨(hX.extremePoints_finite.inter_of_left _).toFinset, by
      rw [Set.Finite.coe_toFinset]
      exact h0⟩
  have hF : IsFaceOf (segment ℝ w u ∩ {x | g x = δ}) (X ∩ {x | g x = δ}) :=
    hface.inter_convex (convex_hyperplane g.isLinear δ)
  have hne : (segment ℝ w u ∩ {x | g x = δ}).Nonempty :=
    inter_hyperplane_nonempty_of_convex (convex_segment w u)
      ⟨⟨u, right_mem_segment ℝ w u, hu⟩, ⟨w, left_mem_segment ℝ w u, hw⟩⟩
  obtain ⟨v, hv⟩ := (hF.polytopeSet hX0).extremePoints_nonempty hne
  rw [hF.extremePoints_eq] at hv
  have hvV : v ∈ extremePoints ℝ X ∩ {x | g x = δ} := by
    have := hv.2
    rw [h0] at this
    exact extremePoints_convexHull_subset this
  have hvseg : v ∈ extremePoints ℝ (segment ℝ w u) := by
    rw [hface.extremePoints_eq]
    exact ⟨hv.1.1, hvV.1⟩
  rw [extremePoints_segment] at hvseg
  have hgv : g v = δ := hvV.2
  rcases hvseg with rfl | rfl
  · exact hw.ne' hgv
  · exact hu.ne hgv

end PolytopeSet

end KalaiD5
