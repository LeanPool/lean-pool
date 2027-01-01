/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.SlackBudget
public import LeanPool.KalaiD5.Geometry.ApexEdges
public import LeanPool.KalaiD5.Geometry.FaceCovers
public import LeanPool.KalaiD5.LocalGeometry.CoverMoment
public import LeanPool.KalaiD5.LocalGeometry.PrismFaces
public import LeanPool.KalaiD5.Rigidity.BarCount

/-!
# A full prism packet has seven or eight vertices

Let `X` be a polytope of dimension `4` with at most nine vertices and charge `u = f₁ - 2 f₀ ≤ 3`,
and `R` a facet of the type of the prism `Δ₂ × Δ₁` whose three squares `Q` lie in facets `G ≠ R`
with five vertices (`hpack`, the five-vertex form of a full prism packet). Write `V(F)` for
`extremePoints ℝ (F : Set E)` and `N(v)` for the set of neighbours of a vertex `v`.
* Step 1 (`exists_apex_of_capped_square`): the mate `G` of a square `Q` has one vertex `p` outside
  `Q`; `p ∉ R` (as `G ∩ R = Q`, `Face.coe_inter_eq_of_rank_eq_add_one`), and `[p, b]` is an edge of
  `G`, hence of `X`, for every `b ∈ V(Q)` (`isEdge_of_diff_eq_singleton`). So `deg_G p ≥ 4`.
* the apex degree lemma (`five_le_natCard_edges_mem_of_facet`): a vertex `q` with `deg_G q ≥ 4` in
  some facet `G` has `deg q ≥ 5`. Otherwise `deg q = 4` (`finrank_le_natCard_edges_mem`), that is
  `α_q = 0`, so `β_q = 0` (`facetExcess_eq_zero_of_degreeExcess_eq_zero`), and
  `∑_{G' ∋ q} (deg_{G'} q - 3) = 2 α_q - β_q = 0` (`finsum_natCard_edges_mem_facets_sub_three`, the
  form of `finsum_natCard_edges_mem_facets`, with the excesses); every term is `≥ 0` (minimum
  degree `3` in the `3`-polytope `G'`) and the term of `G` is `≥ 1`.
* Edges are counted by vertex pairs (`edgeBars`, `PolytopeSet.ncard_edgeBars`):
  `natCard_edges_add_le` gives `f₁(X) ≥ f₁(R) + |S₁| + |S₂| + |S₃|` for three vertices
  `v₁, v₂, v₃ ∉ R` and sets `S_i ⊆ N(v_i)`, when the pairs `s(v_i, z)`, `z ∈ S_i`, are distinct.
* Steps 2-4 at `f₀ = 9`, where `f₁ = u + 2 f₀ ≤ 21`. If an exterior vertex `a` is adjacent to all
  six vertices of `R`, and `x, y` are the two other exterior vertices, then
  `f₁ ≥ 9 + deg x + (deg y - 1) + 6 ≥ 22` (Steps 2 and 4: the edges of `R`, those at `x`, those at
  `y` other than `[x, y]`, and the six edges `[a, r]`). This is the case if two squares share their
  apex, since `V(R)` is the union of their vertex sets (`prism_extremePoints_eq_union_squares`). If
  the three apices are distinct (Step 3), then `f₁ ≥ 9 + deg a₁ + 4 + 4 ≥ 22` by
  `deg a₁ ≥ 5`.

The original argument splits Steps 2 and 4 by the number of apex values and counts `≥ 23` and `≥
22` edges;
here both are the single count above, which needs no adjacency between the exterior vertices.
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

/-- **Apex degree lemma**: in a polytope `X` of dimension `4`, a vertex `q` that lies in at least
four edges of some facet `G` lies in at least five edges of `X`. -/
private theorem five_le_natCard_edges_mem_of_facet (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {q : E} (hq : q ∈ extremePoints ℝ X) {G : Face X}
    (hG : G.rank = 4) (hqG : q ∈ (G : Set E))
    (hdeg : 4 ≤ Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ q ∈ (K : Set E)}) :
    5 ≤ Nat.card {K : Face X // K.rank = 2 ∧ q ∈ (K : Set E)} := by
  have hmin := hX.finrank_le_natCard_edges_mem hq
  rw [h4] at hmin
  by_contra hlt
  have hα : degreeExcess X q = 0 := by
    unfold degreeExcess
    omega
  have hsum := hX.finsum_natCard_edges_mem_facets_sub_three h4 hq
  rw [hα, hX.facetExcess_eq_zero_of_degreeExcess_eq_zero h4 hq hα] at hsum
  have := hX.finite_face
  have := Fintype.ofFinite {G : Face X // G.rank = 4 ∧ q ∈ (G : Set E)}
  rw [finsum_eq_sum_of_fintype] at hsum
  -- every facet `G' ∋ q` has `deg_{G'} q ≥ 3`
  have hnn : ∀ G' : {G : Face X // G.rank = 4 ∧ q ∈ (G : Set E)},
      0 ≤ (Nat.card {K : Face (G'.val : Set E) // K.rank = 2 ∧ q ∈ (K : Set E)} : ℤ) - 3 := by
    intro G'
    have hG'P : PolytopeSet (G'.val : Set E) := G'.val.isFaceOf.polytopeSet hX
    have h := hG'P.finrank_le_natCard_edges_mem (mem_extremePoints_face.2 ⟨G'.property.2, hq⟩)
    rw [G'.val.finrank_vectorSpan_of_rank_eq_add_one (k := 3) G'.property.1] at h
    omega
  have h1 := Finset.single_le_sum (fun G' _ ↦ hnn G')
    (Finset.mem_univ (⟨G, hG, hqG⟩ : {G : Face X // G.rank = 4 ∧ q ∈ (G : Set E)}))
  simp only at h1
  omega

/-- **Step 1** of the low charge packet theorem: let `Q` be a face of rank `3` with four vertices
of a
facet `R` of a four-polytope `X`, and `G ≠ R` a facet through `Q` with five vertices. Then the
vertex `p` of `G` outside `Q` is a vertex of `X` outside `R`, adjacent to every vertex of `Q`, and
it lies in at least five edges of `X` (the apex degree lemma, as `deg_G p ≥ 4`). -/
private theorem exists_apex_of_capped_square (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {R Q G : Face X} (hR : R.rank = 4) (hQ : Q.rank = 3)
    (hQ4 : (extremePoints ℝ (Q : Set E)).ncard = 4) (hQR : Q ≤ R) (hG : G.rank = 4)
    (hQG : Q ≤ G) (hGR : G ≠ R) (hG5 : (extremePoints ℝ (G : Set E)).ncard = 5) :
    ∃ p, p ∈ extremePoints ℝ X ∧ p ∉ (R : Set E) ∧
      (∀ b ∈ extremePoints ℝ (Q : Set E), IsEdge X p b) ∧ 5 ≤ {z | IsEdge X p z}.ncard := by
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
  -- the edges `[p, b]` of `G`, `b ∈ V(Q)`
  have hedgeG : ∀ b ∈ extremePoints ℝ (Q : Set E), IsEdge (G : Set E) p b := fun b hb ↦
    isEdge_of_diff_eq_singleton hGP ⟨Q, Q.isFaceOf.of_subset G.isFaceOf hQG'⟩ hp hb
  have hdegG : 4 ≤ Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ p ∈ (K : Set E)} := by
    rw [hGP.natCard_edges_mem_eq_ncard_isEdge hp'.1, ← hQ4]
    exact ncard_le_ncard hedgeG (hGP.extremePoints_finite.subset fun z hz ↦
      IsEdge.mem_extremePoints_right hz)
  refine ⟨p, hpX, fun hpR ↦ hp'.2 ?_, fun b hb ↦ ?_, ?_⟩
  · rw [← Face.coe_inter_eq_of_rank_eq_add_one hX hQG hQR (by omega) (by omega) hGR]
    exact ⟨hpG, hpR⟩
  · exact (isEdge_face_iff G hpG (hQG' (extremePoints_subset hb))).1 (hedgeG b hb)
  · rw [← hX.natCard_edges_mem_eq_ncard_isEdge hpX]
    exact five_le_natCard_edges_mem_of_facet hX h4 hpX hG hpG hdegG

/-- **Edges counted by vertex pairs**: for a face `R` of `X`, three distinct points
`v₁, v₂, v₃ ∉ R` and sets `S_i` of neighbours of `v_i`, with `v₁ ∉ S₂ ∪ S₃` and `v₂ ∉ S₃`,
`f₁(X) ≥ f₁(R) + |S₁| + |S₂| + |S₃|`. The pairs of the edges of `R` and the pairs `s(v_i, z)`,
`z ∈ S_i`, are distinct pairs of edges of `X` (`PolytopeSet.ncard_edgeBars`). -/
private theorem natCard_edges_add_le (hX : PolytopeSet X) (R : Face X) {v₁ v₂ v₃ : E}
    {S₁ S₂ S₃ : Set E} (hv₁ : v₁ ∉ (R : Set E)) (hv₂ : v₂ ∉ (R : Set E))
    (hv₃ : v₃ ∉ (R : Set E)) (h₁₂ : v₁ ≠ v₂) (h₁₃ : v₁ ≠ v₃) (h₂₃ : v₂ ≠ v₃)
    (hS₁ : ∀ z ∈ S₁, IsEdge X v₁ z) (hS₂ : ∀ z ∈ S₂, IsEdge X v₂ z)
    (hS₃ : ∀ z ∈ S₃, IsEdge X v₃ z) (h₁₂' : v₁ ∉ S₂) (h₁₃' : v₁ ∉ S₃) (h₂₃' : v₂ ∉ S₃) :
    Nat.card {K : Face (R : Set E) // K.rank = 2} + S₁.ncard + S₂.ncard + S₃.ncard ≤
      Nat.card {K : Face X // K.rank = 2} := by
  have hRP : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  rw [← hRP.ncard_edgeBars, ← hX.ncard_edgeBars]
  have hfin : (edgeBars X).Finite := by
    refine ((hX.extremePoints_finite.prod hX.extremePoints_finite).image
      (fun p : E × E ↦ s(p.1, p.2))).subset ?_
    rintro _ ⟨x, y, rfl, hxy⟩
    exact ⟨(x, y), ⟨hxy.symm.mem_extremePoints_right, hxy.mem_extremePoints_right⟩, rfl⟩
  let st : E → Set E → Set (Sym2 E) := fun v S ↦ (fun z ↦ s(v, z)) '' S
  have hst : ∀ v S, (st v S).ncard = S.ncard := fun v S ↦
    ncard_image_of_injective S fun z z' h ↦ Sym2.congr_right.1 h
  have hstX : ∀ {v S}, (∀ z ∈ S, IsEdge X v z) → st v S ⊆ edgeBars X := by
    rintro v S hS _ ⟨z, hz, rfl⟩
    exact ⟨v, z, rfl, hS z hz⟩
  have hRX : edgeBars (R : Set E) ⊆ edgeBars X := by
    rintro _ ⟨x, y, rfl, hxy⟩
    obtain ⟨hx, hy⟩ := hxy.mem_and_mem
    exact ⟨x, y, rfl, (isEdge_face_iff R hx hy).1 hxy⟩
  -- a pair at a point outside `R` is not a pair of an edge of `R`
  have hdR : ∀ {v S}, v ∉ (R : Set E) → Disjoint (edgeBars (R : Set E)) (st v S) := by
    rintro v S hv
    refine disjoint_left.2 ?_
    rintro _ ⟨x, y, rfl, hxy⟩ ⟨z, -, hz⟩
    have hvm : v ∈ s(x, y) := hz ▸ Sym2.mem_mk_left v z
    obtain ⟨hx, hy⟩ := hxy.mem_and_mem
    rcases Sym2.mem_iff.1 hvm with rfl | rfl
    exacts [hv hx, hv hy]
  -- pairs at distinct points
  have hd : ∀ {v w S T}, v ≠ w → v ∉ T → Disjoint (st v S) (st w T) := by
    rintro v w S T hvw hvT
    refine disjoint_left.2 ?_
    rintro _ ⟨z, -, rfl⟩ ⟨z', hz', h⟩
    rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact hvw h1.symm
    · exact hvT (h2 ▸ hz')
  have hsub : edgeBars (R : Set E) ∪ st v₁ S₁ ∪ st v₂ S₂ ∪ st v₃ S₃ ⊆ edgeBars X :=
    union_subset (union_subset (union_subset hRX (hstX hS₁)) (hstX hS₂)) (hstX hS₃)
  have hfR := hfin.subset hRX
  have hf₁ := hfin.subset (hstX hS₁)
  have hf₂ := hfin.subset (hstX hS₂)
  have hf₃ := hfin.subset (hstX hS₃)
  have h := ncard_le_ncard hsub hfin
  rw [ncard_union_eq (disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨hdR hv₃, hd h₁₃ h₁₃'⟩,
      hd h₂₃ h₂₃'⟩) ((hfR.union hf₁).union hf₂) hf₃,
    ncard_union_eq (disjoint_union_left.2 ⟨hdR hv₂, hd h₁₂ h₁₂'⟩) (hfR.union hf₁) hf₂,
    ncard_union_eq (hdR hv₁) hfR hf₁, hst, hst, hst] at h
  exact h

/-- **Part (a), `f₀ ∈ {7, 8}`** (Steps 1-4). Let `X` be a polytope of
dimension `4` with at most nine vertices and charge at most `3`, and `R` a facet of the type of the
prism `Δ₂ × Δ₁` such that every square `Q` of `R` (a face of rank `3` with four vertices) lies in a
facet `G ≠ R` with five vertices (the five-vertex form of a full prism packet). Then `X` has seven
or eight vertices. -/
theorem ncard_extremePoints_eq_seven_or_eight_of_prismPacket (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h9 : (extremePoints ℝ X).ncard ≤ 9)
    (hu : charge X ≤ 3) {R : Face X} (hR : R.rank = 4)
    (hRP : CombEquiv (R : Set E) (simplexModel 2 ×ˢ simplexModel 1))
    (hpack : ∀ Q : Face X, Q.rank = 3 → (extremePoints ℝ (Q : Set E)).ncard = 4 → Q ≤ R →
      ∃ G : Face X, G.rank = 4 ∧ Q ≤ G ∧ G ≠ R ∧ (extremePoints ℝ (G : Set E)).ncard = 5) :
    (extremePoints ℝ X).ncard = 7 ∨ (extremePoints ℝ X).ncard = 8 := by
  have hRpoly : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  obtain ⟨-, hR6, hR9, -, -, hsq, -⟩ := hRP.prism_faces hRpoly
  have hVRsub : ∀ {C : Face (R : Set E)} {z : E}, z ∈ extremePoints ℝ (C : Set E) →
      z ∈ (R : Set E) := fun {C} _ hz ↦ C.isFaceOf.isExtreme.subset (extremePoints_subset hz)
  -- Step 1: the apex of the mate of each square of `R`
  let Sq := {C : Face (R : Set E) // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4}
  have hapex : ∀ C : Sq, ∃ p, p ∈ extremePoints ℝ X ∧ p ∉ (R : Set E) ∧
      (∀ b ∈ extremePoints ℝ (C.val : Set E), IsEdge X p b) ∧ 5 ≤ {z | IsEdge X p z}.ncard := by
    rintro ⟨C, hC, hC4⟩
    have hCR : R.ofFace C ≤ R := fun z hz ↦ C.isFaceOf.isExtreme.subset hz
    obtain ⟨G, hG, hQG, hGR, hG5⟩ := hpack (R.ofFace C) hC hC4 hCR
    exact exists_apex_of_capped_square hX h4 hR hC hC4 hCR hG hQG hGR hG5
  choose p hpX hpR hpe hp5 using hapex
  -- the exterior vertices: `f₀(X) = 6 + |V(X) \ R|`
  have hT : (extremePoints ℝ X).ncard = 6 + (extremePoints ℝ X \ (R : Set E)).ncard := by
    have hVR : extremePoints ℝ X ∩ R = extremePoints ℝ (R : Set E) := by
      ext v
      rw [mem_extremePoints_face, mem_inter_iff, and_comm]
    have h := ncard_inter_add_ncard_sdiff_eq_ncard (extremePoints ℝ X) (R : Set E)
      hX.extremePoints_finite
    rw [hVR, hR6] at h
    omega
  have hTfin : (extremePoints ℝ X \ (R : Set E)).Finite :=
    hX.extremePoints_finite.subset sdiff_subset
  -- three distinct squares
  obtain ⟨C₁, C₂, C₃, h12, h13, h23, -⟩ := ncard_eq_three.1
    (show (univ : Set Sq).ncard = 3 by rw [ncard_univ]; exact hsq)
  have hT1 : 0 < (extremePoints ℝ X \ (R : Set E)).ncard :=
    (ncard_pos hTfin).2 ⟨p C₁, hpX C₁, hpR C₁⟩
  suffices hne : (extremePoints ℝ X).ncard ≠ 9 by omega
  intro h9'
  -- at nine vertices, `f₁ = u + 2 f₀ ≤ 21`
  have hf1 : Nat.card {K : Face X // K.rank = 2} ≤ 21 := by
    unfold charge at hu
    rw [h9'] at hu
    push_cast at hu
    omega
  have hdeg4 : ∀ {v : E}, v ∈ extremePoints ℝ X → 4 ≤ {z | IsEdge X v z}.ncard := fun hv ↦ by
    have h := hX.finrank_le_natCard_edges_mem hv
    rwa [h4, hX.natCard_edges_mem_eq_ncard_isEdge hv] at h
  -- Steps 2 and 4: an exterior vertex adjacent to all of `V(R)` gives `f₁ ≥ 22`
  have hA : ∀ a ∈ extremePoints ℝ X \ (R : Set E),
      (∀ r ∈ extremePoints ℝ (R : Set E), IsEdge X a r) → False := by
    intro a ha haR
    obtain ⟨x, y, hxy, hxy'⟩ := ncard_eq_two.1 (show ((extremePoints ℝ X \ (R : Set E)) \ {a}).ncard
      = 2 by rw [ncard_sdiff_singleton_of_mem ha]; omega)
    have hx : x ∈ (extremePoints ℝ X \ (R : Set E)) \ {a} := by rw [hxy']; exact Or.inl rfl
    have hy : y ∈ (extremePoints ℝ X \ (R : Set E)) \ {a} := by rw [hxy']; exact Or.inr rfl
    have hdy := hdeg4 hy.1.1
    have hxa : x ≠ a := fun h ↦ hx.2 h
    have hya : y ≠ a := fun h ↦ hy.2 h
    have hdy' := pred_ncard_le_ncard_sdiff_singleton {z | IsEdge X y z} x
    have h := natCard_edges_add_le hX R hx.1.2 hy.1.2 ha.2 hxy hxa hya
      (S₁ := {z | IsEdge X x z}) (S₂ := {z | IsEdge X y z} \ {x})
      (S₃ := extremePoints ℝ (R : Set E)) (fun z hz ↦ hz) (fun z hz ↦ hz.1) haR
      (fun h ↦ h.2 rfl) (fun h ↦ hx.1.2 h.1) (fun h ↦ hy.1.2 h.1)
    rw [hR9, hR6] at h
    have := hdeg4 hx.1.1
    omega
  -- two squares with a common apex: the apex is adjacent to `V(R) = V(Q) ∪ V(Q')`
  have hinj : ∀ C C' : Sq, C ≠ C' → p C ≠ p C' := by
    intro C C' hne heq
    refine hA (p C) ⟨hpX C, hpR C⟩ fun r hr ↦ ?_
    rw [hRP.prism_extremePoints_eq_union_squares hRpoly C.property.1 C.property.2 C'.property.1
        C'.property.2
      fun h ↦ hne (Subtype.ext h)] at hr
    rcases hr with hr | hr
    · exact hpe C r hr
    · rw [heq]
      exact hpe C' r hr
  -- Step 3: three distinct apices give `f₁ ≥ 9 + 5 + 4 + 4`
  have h := natCard_edges_add_le hX R (hpR C₁) (hpR C₂) (hpR C₃) (hinj _ _ h12) (hinj _ _ h13)
    (hinj _ _ h23) (S₁ := {z | IsEdge X (p C₁) z}) (S₂ := extremePoints ℝ (C₂.val : Set E))
    (S₃ := extremePoints ℝ (C₃.val : Set E)) (fun z hz ↦ hz) (hpe C₂) (hpe C₃)
    (fun h ↦ hpR C₁ (hVRsub h)) (fun h ↦ hpR C₁ (hVRsub h)) (fun h ↦ hpR C₂ (hVRsub h))
  rw [hR9, C₂.property.2, C₃.property.2] at h
  have := hp5 C₁
  omega

end PolytopeSet

end KalaiD5
