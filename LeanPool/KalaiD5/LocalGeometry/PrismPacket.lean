/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.VertexDegree
public import LeanPool.KalaiD5.Geometry.ApexEdges
public import LeanPool.KalaiD5.Geometry.FaceCovers
public import LeanPool.KalaiD5.LocalGeometry.TwoExteriorCounts

/-!
# The common apex of a full prism packet at eight vertices

Let `X` be a polytope of dimension `4` with eight vertices and charge `u = f₁ - 2 f₀ ≤ 3`, and `R` a
facet of the type of the prism `Δ₂ × Δ₁`. The packet hypothesis `hpack` is the five-vertex form of a
full prism packet: every square `Q` of `R` (a face of rank `3` with four vertices) lies in a facet
`G ≠ R` with five vertices. Write `V(F)` for `extremePoints ℝ (F : Set E)`.
* Step 1 (`exists_apex_of_mate`): such a mate has one vertex `p` outside `Q`, `p ∉ R` (as
  `G ∩ R = Q`, `Face.coe_inter_eq_of_rank_eq_add_one`), `p` is adjacent to `V(Q)`
  (`isEdge_of_diff_eq_singleton`, in the `3`-polytope `G`), and every facet `G' ≠ R` through
  `Q` has `V(G') = V(Q) ⊔ {p}` (`eq_of_le_facets`).
* Step 2 (`PolytopeSet.exists_apex_of_prismPacket`): `f₀(R) = 6` (`CombEquiv.prism_faces`),
  so `V(X) \ R = {x, y}`. The three squares of `R` have their apices in `{x, y}`, so by pigeonhole
  two distinct squares share an apex `a`, which is adjacent to all of
  `V(R) = V(Q₁) ∪ V(Q₂)` (`CombEquiv.prism_extremePoints_eq_union_squares`). Let `w` be the other
  exterior vertex. By the two exterior lemma (f) (`natCard_edges_two_exterior`),
  `f₁(X) = 9 + 6 + |U| + 1` with `U` the common neighbours of `a` and `w` in `R`, so `|U| ≤ 3`
  from `u ≤ 3`. A square with apex `w` would give `V(Q) ⊆ U`, `|U| ≥ 4`; so every mate has apex `a`.
* Step 5: `U = N(w) ∩ V(R)`, as `a` is adjacent to all of `V(R)`, and `N(w) = U ⊔ {a}` (the edge
  `[a, w]` is the two exterior lemma (a)). With `deg w ≥ 4` (`finrank_le_natCard_edges_mem`) and
  `|U| ≤ 3`, `|U| = 3` and `deg w = 4`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- The vertices of a face `G` of `P` are the vertices of `P` in `G`. -/
private theorem mem_extremePoints_face {P : Set E} {G : Face P} {w : E} :
    w ∈ extremePoints ℝ (G : Set E) ↔ w ∈ (G : Set E) ∧ w ∈ extremePoints ℝ P := by
  have h : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ P :=
    G.isFaceOf.extremePoints_eq
  rw [h]
  rfl

/-- **Step 1** of the low charge packet theorem: let `Q` be a face of rank `3` with four vertices
of a
facet `R` of a four-polytope `X`, and `G ≠ R` a facet through `Q` with five vertices. Then `G` has
one vertex `p` outside `Q`; `p` is a vertex of `X` outside `R` (as `G ∩ R = Q`), adjacent to every
vertex of `Q` (`isEdge_of_diff_eq_singleton` in the `3`-polytope `G`), and every facet `G' ≠ R`
through `Q` has the vertices `V(Q) ⊔ {p}`, being `G` by. -/
private theorem exists_apex_of_mate (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    {R Q G : Face X} (hR : R.rank = 4) (hQ : Q.rank = 3)
    (hQ4 : (extremePoints ℝ (Q : Set E)).ncard = 4) (hQR : Q ≤ R) (hG : G.rank = 4)
    (hQG : Q ≤ G) (hGR : G ≠ R) (hG5 : (extremePoints ℝ (G : Set E)).ncard = 5) :
    ∃ p, p ∈ extremePoints ℝ X ∧ p ∉ (R : Set E) ∧
      (∀ b ∈ extremePoints ℝ (Q : Set E), IsEdge X p b) ∧
      ∀ G' : Face X, G'.rank = 4 → Q ≤ G' → G' ≠ R →
        extremePoints ℝ (G' : Set E) = insert p (extremePoints ℝ (Q : Set E)) := by
  have hGP : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  have hQG' : (Q : Set E) ⊆ G := SetLike.coe_subset_coe.2 hQG
  have hVQ : extremePoints ℝ (G : Set E) ∩ (Q : Set E) = extremePoints ℝ (Q : Set E) := by
    ext v
    rw [mem_inter_iff, mem_extremePoints_face, mem_extremePoints_face]
    exact ⟨fun ⟨⟨_, hv⟩, hvQ⟩ ↦ ⟨hvQ, hv⟩, fun ⟨hvQ, hv⟩ ↦ ⟨⟨hQG' hvQ, hv⟩, hvQ⟩⟩
  have h := ncard_inter_add_ncard_sdiff_eq_ncard (extremePoints ℝ (G : Set E)) (Q : Set E)
    hGP.extremePoints_finite
  rw [hVQ, hQ4, hG5] at h
  obtain ⟨p, hp⟩ := ncard_eq_one.1
    (show (extremePoints ℝ (G : Set E) \ (Q : Set E)).ncard = 1 by omega)
  have hp' : p ∈ extremePoints ℝ (G : Set E) \ (Q : Set E) := by rw [hp]; rfl
  obtain ⟨hpG, hpX⟩ := mem_extremePoints_face.1 hp'.1
  have hGQ : extremePoints ℝ (G : Set E) = insert p (extremePoints ℝ (Q : Set E)) := by
    ext v
    refine ⟨fun hv ↦ ?_, ?_⟩
    · by_cases hvQ : v ∈ (Q : Set E)
      · exact Or.inr (mem_extremePoints_face.2 ⟨hvQ, (mem_extremePoints_face.1 hv).2⟩)
      · have hv' : v ∈ extremePoints ℝ (G : Set E) \ (Q : Set E) := ⟨hv, hvQ⟩
        rw [hp] at hv'
        exact Or.inl hv'
    · rintro (rfl | hv)
      · exact hp'.1
      · exact mem_extremePoints_face.2
          ⟨hQG' (mem_extremePoints_face.1 hv).1, (mem_extremePoints_face.1 hv).2⟩
  refine ⟨p, hpX, fun hpR ↦ hp'.2 ?_, fun b hb ↦ ?_, fun G' hG' hQG'' hG'R ↦ ?_⟩
  · rw [← Face.coe_inter_eq_of_rank_eq_add_one hX hQG hQR (by omega) (by omega) hGR]
    exact ⟨hpG, hpR⟩
  · exact (isEdge_face_iff G hpG (hQG' (extremePoints_subset hb))).1
      (isEdge_of_diff_eq_singleton hGP ⟨Q, Q.isFaceOf.of_subset G.isFaceOf hQG'⟩ hp hb)
  · rw [← eq_of_le_facets hX h4 hQ hQR hQG hQG'' hR hG hG' hGR.symm hG'R.symm]
    exact hGQ

/-- **Steps 1, 2 and 5 at eight vertices**. Let `X` be a polytope
of dimension `4` with eight vertices and charge at most `3`, and `R` a facet of the type of the
prism `Δ₂ × Δ₁` such that every square `Q` of `R` lies in a facet `G ≠ R` with five vertices (the
five-vertex form of a full prism packet). Then `V(X) \ R = {a, w}` with
`a ≠ w`, where `a` is adjacent to every vertex of `R` and is the common apex of the mates
(`V(G) = V(Q) ⊔ {a}` for every square `Q` of `R` and every facet `G ≠ R` through `Q`), and `w` lies
in exactly four edges, three of them to vertices of `R`. -/
theorem exists_apex_of_prismPacket (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h8 : (extremePoints ℝ X).ncard = 8) (hu : charge X ≤ 3) {R : Face X} (hR : R.rank = 4)
    (hRP : CombEquiv (R : Set E) (simplexModel 2 ×ˢ simplexModel 1))
    (hpack : ∀ Q : Face X, Q.rank = 3 → (extremePoints ℝ (Q : Set E)).ncard = 4 → Q ≤ R →
      ∃ G : Face X, G.rank = 4 ∧ Q ≤ G ∧ G ≠ R ∧ (extremePoints ℝ (G : Set E)).ncard = 5) :
    ∃ a w : E, a ≠ w ∧ extremePoints ℝ X \ (R : Set E) = {a, w} ∧
      (∀ r ∈ extremePoints ℝ (R : Set E), IsEdge X a r) ∧
      (∀ Q G : Face X, Q.rank = 3 → (extremePoints ℝ (Q : Set E)).ncard = 4 → Q ≤ R →
        G.rank = 4 → Q ≤ G → G ≠ R →
          extremePoints ℝ (G : Set E) = insert a (extremePoints ℝ (Q : Set E))) ∧
      Nat.card {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)} = 4 ∧
      {r ∈ extremePoints ℝ (R : Set E) | IsEdge X w r}.ncard = 3 := by
  have hRpoly : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  obtain ⟨-, hR6, hR9, -, -, hsq, -⟩ := hRP.prism_faces hRpoly
  have hNfin : ∀ q : E → Prop, {r ∈ extremePoints ℝ (R : Set E) | q r}.Finite := fun q ↦
    hRpoly.extremePoints_finite.subset (sep_subset _ _)
  -- Step 1: the apex of the mate of each square of `R`
  have hapex : ∀ Q : Face X, Q.rank = 3 → (extremePoints ℝ (Q : Set E)).ncard = 4 → Q ≤ R →
      ∃ p, p ∈ extremePoints ℝ X ∧ p ∉ (R : Set E) ∧
        (∀ b ∈ extremePoints ℝ (Q : Set E), IsEdge X p b) ∧
        ∀ G : Face X, G.rank = 4 → Q ≤ G → G ≠ R →
          extremePoints ℝ (G : Set E) = insert p (extremePoints ℝ (Q : Set E)) := by
    intro Q hQ hQ4 hQR
    obtain ⟨G, hG, hQG, hGR, hG5⟩ := hpack Q hQ hQ4 hQR
    exact exists_apex_of_mate hX h4 hR hQ hQ4 hQR hG hQG hGR hG5
  -- the two exterior vertices: `f₀(X) = f₀(R) + 2`
  obtain ⟨x, y, hxy, hext⟩ : ∃ x y, x ≠ y ∧ extremePoints ℝ X \ (R : Set E) = {x, y} := by
    refine ncard_eq_two.1 ?_
    have hVR : extremePoints ℝ X ∩ R = extremePoints ℝ (R : Set E) := by
      ext v
      rw [mem_extremePoints_face, mem_inter_iff, and_comm]
    have h := ncard_inter_add_ncard_sdiff_eq_ncard (extremePoints ℝ X) (R : Set E)
      hX.extremePoints_finite
    rw [hVR, hR6, h8] at h
    omega
  -- Step 2: by pigeonhole, two distinct squares of `R` share their apex `a`
  have hap : ∀ C : {C : Face (R : Set E) // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4},
      ∃ p ∈ ({x, y} : Set E), ∀ b ∈ extremePoints ℝ (C.val : Set E), IsEdge X p b := by
    rintro ⟨C, hC, hC4⟩
    obtain ⟨p, hpX, hpR, hpe, -⟩ := hapex (R.ofFace C) (by rw [Face.rank_ofFace]; exact hC) hC4
      fun z hz ↦ C.isFaceOf.isExtreme.subset hz
    exact ⟨p, hext ▸ ⟨hpX, hpR⟩, hpe⟩
  choose f hf hfe using hap
  obtain ⟨C₁, C₂, hne, hf12⟩ : ∃ C₁ C₂, C₁ ≠ C₂ ∧ f C₁ = f C₂ := by
    by_contra! hinj
    have h := Nat.card_le_card_of_injective (fun C ↦ (⟨f C, hf C⟩ : ({x, y} : Set E)))
      fun C₁ C₂ h ↦ by_contra fun hne ↦ hinj C₁ C₂ hne (congrArg Subtype.val h)
    rw [hsq, Nat.card_coe_set_eq, ncard_pair hxy] at h
    omega
  obtain ⟨a, haxy, haR⟩ : ∃ a ∈ ({x, y} : Set E),
      ∀ r ∈ extremePoints ℝ (R : Set E), IsEdge X a r := by
    refine ⟨f C₁, hf C₁, fun r hr ↦ ?_⟩
    rw [hRP.prism_extremePoints_eq_union_squares hRpoly C₁.property.1 C₁.property.2 C₂.property.1
        C₂.property.2
      fun h ↦ hne (Subtype.ext h)] at hr
    rcases hr with hr | hr
    · exact hfe C₁ r hr
    · rw [hf12]
      exact hfe C₂ r hr
  -- `w` is the other exterior vertex
  obtain ⟨w, haw, hext'⟩ : ∃ w, a ≠ w ∧ extremePoints ℝ X \ (R : Set E) = {a, w} := by
    rcases haxy with h | h
    · subst h
      exact ⟨y, hxy, hext⟩
    · have h : a = y := h
      subst h
      exact ⟨x, hxy.symm, hext.trans (pair_comm _ _)⟩
  have ha : a ∈ extremePoints ℝ X \ (R : Set E) := by rw [hext']; exact Or.inl rfl
  have hw : w ∈ extremePoints ℝ X \ (R : Set E) := by rw [hext']; exact Or.inr rfl
  -- the two exterior lemma (f): `f₁(X) = 9 + 6 + |U| + 1`, so `|U| ≤ 3` from `u ≤ 3`
  have hU : {r ∈ extremePoints ℝ (R : Set E) | IsEdge X a r ∧ IsEdge X w r}.ncard ≤ 3 := by
    have hcount := natCard_edges_two_exterior hX h4 hR haw hext'
    rw [hR9, hR6] at hcount
    unfold charge at hu
    rw [hcount, h8] at hu
    push_cast at hu
    omega
  -- every mate has the apex `a`: an apex `w` would put the four vertices of its square in `U`
  have hall : ∀ Q G : Face X, Q.rank = 3 → (extremePoints ℝ (Q : Set E)).ncard = 4 → Q ≤ R →
      G.rank = 4 → Q ≤ G → G ≠ R →
        extremePoints ℝ (G : Set E) = insert a (extremePoints ℝ (Q : Set E)) := by
    intro Q G hQ hQ4 hQR hG hQG hGR
    obtain ⟨p, hpX, hpR, hpe, hpG⟩ := hapex Q hQ hQ4 hQR
    have hp : p ∈ ({a, w} : Set E) := hext' ▸ ⟨hpX, hpR⟩
    rcases hp with h | h
    · rw [← h]
      exact hpG G hG hQG hGR
    · have h : p = w := h
      subst h
      have hsub : extremePoints ℝ (Q : Set E) ⊆
          {r ∈ extremePoints ℝ (R : Set E) | IsEdge X a r ∧ IsEdge X p r} := fun b hb ↦ by
        have hbR : b ∈ extremePoints ℝ (R : Set E) := mem_extremePoints_face.2
          ⟨hQR (mem_extremePoints_face.1 hb).1, (mem_extremePoints_face.1 hb).2⟩
        exact ⟨hbR, haR b hbR, hpe b hb⟩
      have := ncard_le_ncard hsub (hNfin _)
      omega
  -- Step 5: `U = N(w) ∩ V(R)` and `N(w) = U ⊔ {a}`, so `|U| = 3` and `deg w = 4`
  have hUw : {r ∈ extremePoints ℝ (R : Set E) | IsEdge X a r ∧ IsEdge X w r} =
      {r ∈ extremePoints ℝ (R : Set E) | IsEdge X w r} := by
    ext r
    exact ⟨fun ⟨hr, _, hwr⟩ ↦ ⟨hr, hwr⟩, fun ⟨hr, hwr⟩ ↦ ⟨hr, haR r hr, hwr⟩⟩
  have hNw : {z | IsEdge X w z} = insert a {r ∈ extremePoints ℝ (R : Set E) | IsEdge X w r} := by
    refine Subset.antisymm (fun z hz ↦ ?_)
      (insert_subset (isEdge_of_two_exterior hX h4 hR haw hext').symm fun z hz ↦ hz.2)
    have hzX := IsEdge.mem_extremePoints_right hz
    by_cases hzR : z ∈ (R : Set E)
    · exact Or.inr ⟨mem_extremePoints_face.2 ⟨hzR, hzX⟩, hz⟩
    · have hz' : z ∈ extremePoints ℝ X \ (R : Set E) := ⟨hzX, hzR⟩
      rw [hext'] at hz'
      rcases hz' with h | h
      · exact Or.inl h
      · exact absurd (show w = z from (h : z = w).symm) (isEdge_iff_isFaceOf_segment.1 hz).1
  have hdeg : Nat.card {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)} =
      {r ∈ extremePoints ℝ (R : Set E) | IsEdge X w r}.ncard + 1 := by
    rw [hX.natCard_edges_mem_eq_ncard_isEdge hw.1, hNw,
      ncard_insert_of_notMem (s := {r ∈ extremePoints ℝ (R : Set E) | IsEdge X w r})
        (fun h ↦ ha.2 h.1.1) (hNfin _)]
  have hmin := hX.finrank_le_natCard_edges_mem hw.1
  rw [h4, hdeg] at hmin
  rw [hUw] at hU
  exact ⟨a, w, haw, hext', haR, hall, by omega, by omega⟩

end PolytopeSet

end KalaiD5
