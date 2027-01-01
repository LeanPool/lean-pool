/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.ApexEdges
public import LeanPool.KalaiD5.LocalGeometry.SharedSquareBases
public import LeanPool.KalaiD5.LocalGeometry.TwoExteriorCounts

/-!
# Shared square bases: at most six vertices per facet, and a six-vertex facet

Setting (SB) of the QQ price theorem: `X` is a polytope of dimension `4` with at most eight
vertices, `Q₁ ≠ Q₂` are square-pyramid facets (five vertices and five facets each) and `C` is a
square (rank `3`, four vertices) with `C ≤ Q₁`, `C ≤ Q₂`. Write `V(F)` for
`extremePoints ℝ (F : Set E)` and `f₁(F)` for the number of faces of rank `2` of `F`.
* Step 1: `V(Q_i) \ C = {a_i}` for an apex `a_i` (`exists_apex`), and every face
  of `X` in `Q_i` other than `Q_i` and `C` has at most three vertices
  (`ncard_extremePoints_le_three_of_apex`), which is
  `PolytopeSet.ncard_extremePoints_le_three_of_diff_eq_singleton` for the polytope `Q_i`.
  The apex is adjacent to every vertex of `C` (`isEdge_apex`, from
  `PolytopeSet.isEdge_of_diff_eq_singleton`, and (F1)).
* (a) `PolytopeSet.ncard_extremePoints_facet_le_six_of_shared_base`: a facet `G` with seven
  vertices misses exactly one vertex `w` of `X`; `w` lies in `Q₁` and in `Q₂` (else `Q_i ⊆ G`),
  so in
  `Q₁ ∩ Q₂ = C`, and `G ∩ Q₁` is a face of `X` in `Q₁` with the four vertices `V(Q₁) \ {w}`, neither
  `Q₁` nor `C`, against Step 1.
* (b), Steps 1-3: `PolytopeSet.exists_labelling_of_shared_base_of_six`. For a facet `R` with six
  vertices and `f₁(X) ≤ 19`, the QQ price theorem (a) gives `f₀(X) = 8` and the labels
  `V(R ∩ C) = {p, q}`, `a = a₁`, `b = a₂` (vertices of `R`) and `V(X) \ R = {x, y} ⊆ V(C)`. The apex
  edges and the edge `R ∩ C = [p, q]` give five edges on `{p, q, a, b}` and `a, b ∈ U`.
  the two exterior lemma (f) and the QQ price theorem (b) give `f₁(X) = 19`, `f₁(R) = 10` and
  `U = {a, b}`, and `not_isEdge_of_natCard_edges_eq_ten` excludes `[a, b]`: at least five edges of
  `R` meet the other two vertices `c, d` (each has degree at least three), so with the six edges on
  `{p, q, a, b}` the facet `R` would have eleven edges.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-! ### Faces and their vertices -/

/-- A vertex of a face `G` of `X` is a vertex of `X` lying in `G`. -/
private theorem mem_extremePoints_face {G : Face X} {w : E} :
    w ∈ extremePoints ℝ (G : Set E) ↔ w ∈ (G : Set E) ∧ w ∈ extremePoints ℝ X := by
  have h : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ X :=
    G.isFaceOf.extremePoints_eq
  rw [h]
  rfl

/-- Two faces of a polytope, one below the other, with the same rank are equal. -/
private theorem eq_of_le_of_rank_eq (hX : PolytopeSet X) {A B : Face X} (hAB : A ≤ B)
    (h : A.rank = B.rank) : A = B :=
  hAB.lt_or_eq.resolve_left fun hlt ↦ by have := Face.rank_strictMono hX hlt; omega

/-! ### Step 1: the apex of a square pyramid -/

/-- A face `C ≤ Q` with four vertices of a facet `Q` with five vertices leaves one vertex of `Q`,
the apex: `V(Q) \ C = {a}`. -/
private theorem exists_apex (hX : PolytopeSet X) {Q C : Face X}
    (hQ5 : (extremePoints ℝ (Q : Set E)).ncard = 5)
    (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hCQ : C ≤ Q) :
    ∃ a, extremePoints ℝ (Q : Set E) \ (C : Set E) = {a} := by
  have hVC : extremePoints ℝ (Q : Set E) ∩ (C : Set E) = extremePoints ℝ (C : Set E) := by
    ext w
    rw [mem_inter_iff, mem_extremePoints_face, mem_extremePoints_face]
    exact ⟨fun ⟨⟨_, hw⟩, hwC⟩ ↦ ⟨hwC, hw⟩, fun ⟨hwC, hw⟩ ↦ ⟨⟨hCQ hwC, hw⟩, hwC⟩⟩
  have h := ncard_inter_add_ncard_sdiff_eq_ncard (extremePoints ℝ (Q : Set E)) (C : Set E)
    (Q.isFaceOf.polytopeSet hX).extremePoints_finite
  rw [hVC, hC4, hQ5] at h
  exact ncard_eq_one.1 (by omega)

/-- **Step 1** of the QQ price theorem: if `V(Q) \ C = {a}` for a facet `Q` and a face `C ≤ Q` of
rank `3`, every face `L ≤ Q` of `X` other than `Q` and `C` has at most three vertices. This is
`ncard_extremePoints_le_three_of_diff_eq_singleton` for the polytope `Q`. -/
private theorem ncard_extremePoints_le_three_of_apex (hX : PolytopeSet X) {Q C L : Face X}
    (hQ : Q.rank = 4) (hC : C.rank = 3) (hCQ : C ≤ Q) {a : E}
    (ha : extremePoints ℝ (Q : Set E) \ (C : Set E) = {a}) (hLQ : L ≤ Q)
    (hLQ' : (L : Set E) ≠ Q) (hLC : L ≠ C) : (extremePoints ℝ (L : Set E)).ncard ≤ 3 :=
  ncard_extremePoints_le_three_of_diff_eq_singleton (Q.isFaceOf.polytopeSet hX)
    (Face.finrank_vectorSpan_of_rank_eq_add_one Q hQ)
    (G := ⟨C, C.isFaceOf.of_subset Q.isFaceOf hCQ⟩) hC ha ⟨L, L.isFaceOf.of_subset Q.isFaceOf hLQ⟩
    hLQ' fun h ↦ hLC (SetLike.coe_injective (by have h' := congrArg Face.carrier h; exact h'))

/-- **Step 2** of the QQ edge floors corollary (b), the apex edges: if `V(Q) \ C = {a}`, then `[a,
w]` is an edge of `X` for every vertex `w` of `C`. By `isEdge_of_diff_eq_singleton` in `Q` and
(F1) (`isEdge_face_iff`). -/
private theorem isEdge_apex (hX : PolytopeSet X) {Q C : Face X} (hCQ : C ≤ Q) {a : E}
    (ha : extremePoints ℝ (Q : Set E) \ (C : Set E) = {a}) {w : E}
    (hw : w ∈ extremePoints ℝ (C : Set E)) : IsEdge X a w := by
  have haQ : a ∈ extremePoints ℝ (Q : Set E) \ (C : Set E) := by rw [ha]; rfl
  refine (isEdge_face_iff Q (extremePoints_subset haQ.1) (hCQ (extremePoints_subset hw))).1 ?_
  exact isEdge_of_diff_eq_singleton (Q.isFaceOf.polytopeSet hX)
    ⟨C, C.isFaceOf.of_subset Q.isFaceOf hCQ⟩ ha hw

/-! ### (a): at most six vertices per facet -/

/-- **Part (a)**: under the hypotheses (SB) of
`ncard_extremePoints_eq_eight_of_shared_base`, every facet of `X` has at most six vertices. A
facet `G` with seven vertices misses one vertex `w` of `X`; `w` lies in `Q₁` and `Q₂` (else
`Q_i ⊆ G`), so in `C = Q₁ ∩ Q₂`, and `G ∩ Q₁` is a face of `X` in `Q₁` with four vertices other
than `Q₁` and `C`, against Step 1. -/
theorem ncard_extremePoints_facet_le_six_of_shared_base (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h8 : (extremePoints ℝ X).ncard ≤ 8)
    {Q₁ Q₂ C : Face X} (hQ₁ : Q₁.rank = 4) (hQ₂ : Q₂.rank = 4) (hne : Q₁ ≠ Q₂)
    (hS₁ : (extremePoints ℝ (Q₁ : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q₁ : Set E) // K.rank = 3} = 5)
    (hS₂ : (extremePoints ℝ (Q₂ : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q₂ : Set E) // K.rank = 3} = 5)
    (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hC₁ : C ≤ Q₁)
    (hC₂ : C ≤ Q₂) (G : Face X) (hG : G.rank = 4) :
    (extremePoints ℝ (G : Set E)).ncard ≤ 6 := by
  by_contra! h7
  have hfin := hX.extremePoints_finite
  -- some vertex of `X` lies outside `G`, as `G ≠ X`
  have hout : (extremePoints ℝ X \ (G : Set E)).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    have hGX : (G : Set E) = X := subset_antisymm G.isFaceOf.isExtreme.subset
      (hX.convexHull_extremePoints.symm.subset.trans (convexHull_min hemp G.isFaceOf.convex))
    have := Face.finrank_vectorSpan_of_rank_eq_add_one G (k := 3) hG
    rw [hGX, h4] at this
    omega
  have hVG : extremePoints ℝ X ∩ (G : Set E) = extremePoints ℝ (G : Set E) := by
    ext v
    rw [mem_inter_iff, mem_extremePoints_face, and_comm]
  have hcount := ncard_inter_add_ncard_sdiff_eq_ncard (extremePoints ℝ X) (G : Set E) hfin
  rw [hVG] at hcount
  have hpos := (ncard_pos hfin.sdiff).2 hout
  obtain ⟨w, hw⟩ := ncard_eq_one.1 (show (extremePoints ℝ X \ (G : Set E)).ncard = 1 by omega)
  have hwX : w ∈ extremePoints ℝ X \ (G : Set E) := by rw [hw]; rfl
  -- the vertices of `X` other than `w` lie in `G`
  have hmemG : ∀ v ∈ extremePoints ℝ X, v ≠ w → v ∈ (G : Set E) := fun v hv hvw ↦ by
    by_contra hvG
    have : v ∈ extremePoints ℝ X \ (G : Set E) := ⟨hv, hvG⟩
    exact hvw (by rwa [hw] at this)
  -- `w` lies in every facet with five vertices
  have hwQ : ∀ Q : Face X, Q.rank = 4 → (extremePoints ℝ (Q : Set E)).ncard = 5 →
      w ∈ (Q : Set E) := fun Q hQ hQ5 ↦ by
    by_contra hwQ
    have hQG : Q ≤ G := by
      have hsub : extremePoints ℝ (Q : Set E) ⊆ G := fun v hv ↦
        hmemG v (mem_extremePoints_face.1 hv).2 fun h ↦ hwQ (h ▸ (mem_extremePoints_face.1 hv).1)
      rw [← SetLike.coe_subset_coe]
      exact (Q.isFaceOf.polytopeSet hX).convexHull_extremePoints.symm.subset.trans
        (convexHull_min hsub G.isFaceOf.convex)
    rw [eq_of_le_of_rank_eq hX hQG (by rw [hQ, hG])] at hQ5
    omega
  have hwC : w ∈ (C : Set E) := by
    rw [← Face.coe_inter_eq_of_rank_eq_add_one hX hC₁ hC₂ (by rw [hQ₁, hC]) (by rw [hQ₂, hC])
      hne]
    exact ⟨hwQ Q₁ hQ₁ hS₁.1, hwQ Q₂ hQ₂ hS₂.1⟩
  obtain ⟨a, ha⟩ := exists_apex hX hS₁.1 hC4 hC₁
  -- the face `G ∩ Q₁` has the four vertices `V(Q₁) \ {w}`
  let L : Face X := ⟨(G : Set E) ∩ Q₁, G.isFaceOf.inter Q₁.isFaceOf⟩
  have hwL : w ∉ (L : Set E) := fun h ↦ hwX.2 h.1
  have hL3 := ncard_extremePoints_le_three_of_apex hX hQ₁ hC hC₁ ha (L := L) (fun _ h ↦ h.2)
    (fun h ↦ hwL (by rw [h]; exact hwQ Q₁ hQ₁ hS₁.1)) (fun h ↦ hwL (by rw [h]; exact hwC))
  have hsub : extremePoints ℝ (Q₁ : Set E) ⊆ insert w (extremePoints ℝ (L : Set E)) := by
    intro v hv
    obtain ⟨hvQ, hvX⟩ := mem_extremePoints_face.1 hv
    by_cases hvw : v = w
    · exact Or.inl hvw
    · exact Or.inr (mem_extremePoints_face.2 ⟨⟨hmemG v hvX hvw, hvQ⟩, hvX⟩)
  have h1 := ncard_le_ncard hsub ((L.isFaceOf.polytopeSet hX).extremePoints_finite.insert w)
  have h2 := ncard_insert_le w (extremePoints ℝ (L : Set E))
  rw [hS₁.1] at h1
  omega

/-! ### Step 3: an edge count in a three-polytope with six vertices -/

/-- An edge `K` of a polytope `R` containing two distinct vertices `c, d` of `R` is the segment
`[c, d]`. -/
private theorem coe_eq_segment_of_mem {R : Set E} (hR : PolytopeSet R) {K : Face R}
    (hK : K.rank = 2) {c d : E} (hc : c ∈ extremePoints ℝ R) (hd : d ∈ extremePoints ℝ R)
    (hcd : c ≠ d) (hcK : c ∈ (K : Set E)) (hdK : d ∈ (K : Set E)) :
    (K : Set E) = segment ℝ c d := by
  obtain ⟨v, -, w, -, hvw, hKs⟩ := (Face.rank_eq_two_iff hR K).1 hK
  have hsub : ({c, d} : Set E) ⊆ {v, w} := by
    rw [← extremePoints_segment v w, ← hKs]
    exact insert_subset (mem_extremePoints_face.2 ⟨hcK, hc⟩)
      (singleton_subset_iff.2 (mem_extremePoints_face.2 ⟨hdK, hd⟩))
  have heq := eq_of_subset_of_ncard_le hsub (by rw [ncard_pair hvw, ncard_pair hcd]) (toFinite _)
  rw [hKs, ← convexHull_pair, ← heq, convexHull_pair]

/-- **Step 3** of the QQ edge floors corollary (b), in the facet: let `R` be a polytope of
dimension `3`
with six vertices and ten edges, and `p, q, a, b` distinct vertices with `[p, q]`, `[p, a]`,
`[q, a]`, `[p, b]`, `[q, b]` edges. Then `[a, b]` is not an edge. Otherwise the six edges on
`{p, q, a, b}` and the at least `3 + 3 - 1 = 5` edges meeting the other two vertices `c, d`
(`finrank_le_natCard_edges_mem`, the cnt vertex degree lemma; only `[c, d]` contains both) would be
eleven edges. -/
private theorem not_isEdge_of_natCard_edges_eq_ten {R : Set E} (hR : PolytopeSet R)
    (h3 : finrank ℝ (vectorSpan ℝ R) = 3) (h6 : (extremePoints ℝ R).ncard = 6)
    (h10 : Nat.card {K : Face R // K.rank = 2} = 10) {p q a b : E}
    (hp : p ∈ extremePoints ℝ R) (hq : q ∈ extremePoints ℝ R) (ha : a ∈ extremePoints ℝ R)
    (hb : b ∈ extremePoints ℝ R) (hpq : p ≠ q) (hpa : p ≠ a) (hpb : p ≠ b) (hqa : q ≠ a)
    (hqb : q ≠ b) (hab : a ≠ b) (epq : IsEdge R p q) (epa : IsEdge R p a) (eqa : IsEdge R q a)
    (epb : IsEdge R p b) (eqb : IsEdge R q b) : ¬ IsEdge R a b := by
  intro eab
  have := hR.finite_face
  -- the two other vertices `c, d`
  obtain ⟨W, hW⟩ : ∃ W : Set E, W = {p, q, a, b} := ⟨_, rfl⟩
  have hW4 : W.ncard = 4 := by
    rw [hW, ncard_insert_of_notMem, ncard_insert_of_notMem, ncard_pair hab]
    · simp [hqa, hqb]
    · simp [hpq, hpa, hpb]
  have hWR : W ⊆ extremePoints ℝ R := by
    rw [hW]
    exact insert_subset hp (insert_subset hq (insert_subset ha (singleton_subset_iff.2 hb)))
  have hcd2 : (extremePoints ℝ R \ W).ncard = 2 := by
    rw [ncard_sdiff hWR (by rw [hW]; exact toFinite _), h6, hW4]
  obtain ⟨c, d, hcd, hcdW⟩ := ncard_eq_two.1 hcd2
  have hc : c ∈ extremePoints ℝ R \ W := by rw [hcdW]; exact mem_insert c {d}
  have hd : d ∈ extremePoints ℝ R \ W := by rw [hcdW]; exact mem_insert_of_mem c rfl
  -- the six edges on `W`
  obtain ⟨Kpq, rpq, spq⟩ := epq
  obtain ⟨Kpa, rpa, spa⟩ := epa
  obtain ⟨Kqa, rqa, sqa⟩ := eqa
  obtain ⟨Kpb, rpb, spb⟩ := epb
  obtain ⟨Kqb, rqb, sqb⟩ := eqb
  obtain ⟨Kab, rab, sab⟩ := eab
  obtain ⟨T, hT⟩ : ∃ T : Set (Face R), T = {Kpq, Kpa, Kqa, Kpb, Kqb, Kab} := ⟨_, rfl⟩
  have hTseg : ∀ K ∈ T, K.rank = 2 ∧ ∃ v ∈ W, ∃ w ∈ W, (K : Set E) = segment ℝ v w := by
    intro K hK
    rw [hT] at hK
    rcases hK with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨‹_›, ?_⟩ <;> rw [hW]
    exacts [⟨p, by simp, q, by simp, spq⟩, ⟨p, by simp, a, by simp, spa⟩,
      ⟨q, by simp, a, by simp, sqa⟩, ⟨p, by simp, b, by simp, spb⟩, ⟨q, by simp, b, by simp, sqb⟩,
      ⟨a, by simp, b, by simp, sab⟩]
  have hV : ∀ {K : Face R} {v w : E}, (K : Set E) = segment ℝ v w →
      extremePoints ℝ (K : Set E) = {v, w} := fun h ↦ by rw [h, extremePoints_segment]
  have hT6 : T.ncard = 6 := by
    rw [hT, ncard_insert_of_notMem, ncard_insert_of_notMem, ncard_insert_of_notMem,
      ncard_insert_of_notMem, ncard_pair]
    all_goals
      try simp only [mem_insert_iff, mem_singleton_iff, not_or]
      try constructorm* _ ∧ _
    all_goals
      intro e
      have := congrArg (fun K : Face R ↦ extremePoints ℝ (K : Set E)) e
      simp only [hV spq, hV spa, hV sqa, hV spb, hV sqb, hV sab, pair_eq_pair_iff] at this
      tauto
  -- at least five edges meet `{c, d}`
  set Ec : Set (Face R) := {K | K.rank = 2 ∧ c ∈ (K : Set E)}
  set Ed : Set (Face R) := {K | K.rank = 2 ∧ d ∈ (K : Set E)}
  have hEc : 3 ≤ Ec.ncard := by
    have h := hR.finrank_le_natCard_edges_mem hc.1
    rw [h3] at h
    exact h.trans_eq (Nat.card_coe_set_eq Ec)
  have hEd : 3 ≤ Ed.ncard := by
    have h := hR.finrank_le_natCard_edges_mem hd.1
    rw [h3] at h
    exact h.trans_eq (Nat.card_coe_set_eq Ed)
  have hEcd : (Ec ∩ Ed).ncard ≤ 1 := by
    rw [ncard_le_one (toFinite _)]
    rintro K ⟨⟨hK, hcK⟩, -, hdK⟩ K' ⟨⟨hK', hcK'⟩, -, hdK'⟩
    exact SetLike.coe_injective ((coe_eq_segment_of_mem hR hK hc.1 hd.1 hcd hcK hdK).trans
      (coe_eq_segment_of_mem hR hK' hc.1 hd.1 hcd hcK' hdK').symm)
  have hunion := ncard_union_add_ncard_inter Ec Ed (toFinite _) (toFinite _)
  -- the edges on `W` avoid `c` and `d`
  have hdisj : Disjoint (Ec ∪ Ed) T := by
    rw [Set.disjoint_left]
    rintro K hK hKT
    obtain ⟨-, v, hv, w, hw, hKs⟩ := hTseg K hKT
    have hmem : ∀ z ∈ extremePoints ℝ R, z ∈ (K : Set E) → z ∈ W := fun z hz hzK ↦ by
      have : z ∈ extremePoints ℝ (K : Set E) := mem_extremePoints_face.2 ⟨hzK, hz⟩
      rw [hV hKs] at this
      rcases this with rfl | rfl
      exacts [hv, hw]
    rcases hK with ⟨-, hcK⟩ | ⟨-, hdK⟩
    exacts [hc.2 (hmem c hc.1 hcK), hd.2 (hmem d hd.1 hdK)]
  have hsub : Ec ∪ Ed ∪ T ⊆ {K : Face R | K.rank = 2} :=
    union_subset (union_subset (fun _ h ↦ h.1) fun _ h ↦ h.1) fun K hK ↦ (hTseg K hK).1
  have hle := ncard_le_ncard hsub (toFinite _)
  rw [ncard_union_eq hdisj (toFinite _) (toFinite _), hT6,
    ← Nat.card_coe_set_eq {K : Face R | K.rank = 2}] at hle
  change _ ≤ Nat.card {K : Face R // K.rank = 2} at hle
  omega

/-! ### (b), Steps 1-3: the labelling of a six-vertex facet -/

/-- The third vertex of `R ∩ Q`: if `V(R) ∩ V(C) = {p, q}`, `R ∩ Q` has three vertices and
`V(Q) \ C = {a}`, then `a` is a vertex of `R`. -/
private theorem apex_mem {R Q C : Face X} {p q a : E}
    (hpq : extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (C : Set E) = {p, q})
    (h3 : (extremePoints ℝ ((R : Set E) ∩ Q)).ncard = 3)
    (ha : extremePoints ℝ (Q : Set E) \ (C : Set E) = {a}) : a ∈ extremePoints ℝ (R : Set E) := by
  have hRQ : extremePoints ℝ ((R : Set E) ∩ Q) =
      extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (Q : Set E) :=
    R.isFaceOf.extremePoints_inter Q.isFaceOf
  rw [hRQ] at h3
  obtain ⟨z, ⟨hzR, hzQ⟩, hz⟩ := exists_mem_notMem_of_ncard_lt_ncard (s := ({p, q} : Set E))
    (by rw [h3]; exact (ncard_insert_le _ _).trans_lt (by rw [ncard_singleton]; norm_num))
    (toFinite _)
  have hzC : z ∉ (C : Set E) := fun hzC ↦ hz <| by
    rw [← hpq]
    exact ⟨hzR, mem_extremePoints_face.2 ⟨hzC, (mem_extremePoints_face.1 hzR).2⟩⟩
  have : z ∈ extremePoints ℝ (Q : Set E) \ (C : Set E) := ⟨hzQ, hzC⟩
  rw [ha, mem_singleton_iff] at this
  exact this ▸ hzR

/-- **Steps 1-3 (b)**: under the hypotheses (SB) of
`ncard_extremePoints_eq_eight_of_shared_base`, let `R` be a facet with six vertices and suppose
`f₁(X) ≤ 19`. Then `f₀(X) = 8`, `f₁(X) = 19` and `f₁(R) = 10`, and the vertices are labelled:
`V(X) \ R = {x, y}`; `p, q, a, b` are distinct vertices of `R` (`V(R ∩ C) = {p, q}`, and `a`, `b`
are the apexes of `Q₁`, `Q₂`); `[p, q]`, `[p, a]`, `[q, a]`, `[p, b]`, `[q, b]` are edges; the set
`U` of the two exterior lemma for `R` and `x, y` is `{a, b}`; and `[a, b]` is not an edge. -/
theorem exists_labelling_of_shared_base_of_six (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h8 : (extremePoints ℝ X).ncard ≤ 8)
    {Q₁ Q₂ C : Face X} (hQ₁ : Q₁.rank = 4) (hQ₂ : Q₂.rank = 4) (hne : Q₁ ≠ Q₂)
    (hS₁ : (extremePoints ℝ (Q₁ : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q₁ : Set E) // K.rank = 3} = 5)
    (hS₂ : (extremePoints ℝ (Q₂ : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q₂ : Set E) // K.rank = 3} = 5)
    (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hC₁ : C ≤ Q₁)
    (hC₂ : C ≤ Q₂) (R : Face X) (hR : R.rank = 4)
    (hR6 : (extremePoints ℝ (R : Set E)).ncard = 6)
    (h19 : Nat.card {K : Face X // K.rank = 2} ≤ 19) :
    (extremePoints ℝ X).ncard = 8 ∧ Nat.card {K : Face X // K.rank = 2} = 19 ∧
      Nat.card {K : Face (R : Set E) // K.rank = 2} = 10 ∧
      ∃ x y p q a b : E, x ≠ y ∧ extremePoints ℝ X \ (R : Set E) = {x, y} ∧
        p ∈ extremePoints ℝ (R : Set E) ∧ q ∈ extremePoints ℝ (R : Set E) ∧
        a ∈ extremePoints ℝ (R : Set E) ∧ b ∈ extremePoints ℝ (R : Set E) ∧
        p ≠ q ∧ p ≠ a ∧ p ≠ b ∧ q ≠ a ∧ q ≠ b ∧ a ≠ b ∧
        IsEdge X p q ∧ IsEdge X p a ∧ IsEdge X q a ∧ IsEdge X p b ∧ IsEdge X q b ∧
        {w ∈ extremePoints ℝ (R : Set E) | IsEdge X x w ∧ IsEdge X y w} = {a, b} ∧
        ¬ IsEdge X a b := by
  obtain ⟨h8', h₁, h₂, h₃⟩ := ncard_extremePoints_eq_eight_of_shared_base hX h4 h8 hQ₁ hQ₂ hne
    hS₁ hS₂ hC hC4 hC₁ hC₂ R hR hR6
  have hinter := Face.coe_inter_eq_of_rank_eq_add_one hX hC₁ hC₂ (by rw [hQ₁, hC])
    (by rw [hQ₂, hC]) hne
  -- Step 1: the labels `p, q` (`V(R ∩ C)`), `a, b` (the apexes) and `x, y` (outside `R`)
  have hRC : extremePoints ℝ ((R : Set E) ∩ C) =
      extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (C : Set E) :=
    R.isFaceOf.extremePoints_inter C.isFaceOf
  rw [inter_assoc, hinter, hRC] at h₃
  obtain ⟨p, q, hpq, hpqV⟩ := ncard_eq_two.1 h₃
  have hpV : p ∈ extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (C : Set E) := by
    rw [hpqV]; exact mem_insert p {q}
  have hqV : q ∈ extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (C : Set E) := by
    rw [hpqV]; exact mem_insert_of_mem p rfl
  obtain ⟨a, ha⟩ := exists_apex hX hS₁.1 hC4 hC₁
  obtain ⟨b, hb⟩ := exists_apex hX hS₂.1 hC4 hC₂
  have haR := apex_mem hpqV h₁ ha
  have hbR := apex_mem hpqV h₂ hb
  have haQ : a ∈ extremePoints ℝ (Q₁ : Set E) \ (C : Set E) := by rw [ha]; rfl
  have hbQ : b ∈ extremePoints ℝ (Q₂ : Set E) \ (C : Set E) := by rw [hb]; rfl
  have hpC : p ∈ (C : Set E) := extremePoints_subset hpV.2
  have hqC : q ∈ (C : Set E) := extremePoints_subset hqV.2
  have hpa : p ≠ a := fun h ↦ haQ.2 (h ▸ hpC)
  have hpb : p ≠ b := fun h ↦ hbQ.2 (h ▸ hpC)
  have hqa : q ≠ a := fun h ↦ haQ.2 (h ▸ hqC)
  have hqb : q ≠ b := fun h ↦ hbQ.2 (h ▸ hqC)
  have hab : a ≠ b := fun h ↦ haQ.2 <| by
    rw [← hinter]
    exact ⟨extremePoints_subset haQ.1, by rw [h]; exact extremePoints_subset hbQ.1⟩
  have hVXR : extremePoints ℝ X ∩ (R : Set E) = extremePoints ℝ (R : Set E) := by
    ext v
    rw [mem_inter_iff, mem_extremePoints_face, and_comm]
  have hcount := ncard_inter_add_ncard_sdiff_eq_ncard (extremePoints ℝ X) (R : Set E)
    hX.extremePoints_finite
  rw [hVXR, hR6, h8'] at hcount
  obtain ⟨x, y, hxy, hext⟩ :=
    ncard_eq_two.1 (show (extremePoints ℝ X \ (R : Set E)).ncard = 2 by omega)
  -- `V(C) \ R = {x, y}`
  have hCR : extremePoints ℝ (C : Set E) \ (R : Set E) = {x, y} := by
    have hsub : extremePoints ℝ (C : Set E) \ (R : Set E) ⊆ {x, y} := by
      rw [← hext]
      exact fun v hv ↦ ⟨(mem_extremePoints_face.1 hv.1).2, hv.2⟩
    refine eq_of_subset_of_ncard_le hsub ?_ (toFinite _)
    have hCRi : extremePoints ℝ (C : Set E) ∩ (R : Set E) = {p, q} := by
      rw [← hpqV]
      ext v
      rw [mem_inter_iff, mem_inter_iff, mem_extremePoints_face (G := R)]
      exact ⟨fun ⟨hv, hvR⟩ ↦ ⟨⟨hvR, (mem_extremePoints_face.1 hv).2⟩, hv⟩,
        fun ⟨⟨hvR, _⟩, hv⟩ ↦ ⟨hv, hvR⟩⟩
    have h := ncard_inter_add_ncard_sdiff_eq_ncard (extremePoints ℝ (C : Set E)) (R : Set E)
      (C.isFaceOf.polytopeSet hX).extremePoints_finite
    rw [hCRi, ncard_pair hpq, hC4] at h
    rw [ncard_pair hxy]
    omega
  have hxC : x ∈ extremePoints ℝ (C : Set E) \ (R : Set E) := by rw [hCR]; exact mem_insert x {y}
  have hyC : y ∈ extremePoints ℝ (C : Set E) \ (R : Set E) := by
    rw [hCR]; exact mem_insert_of_mem x rfl
  -- Step 2: the forced edges
  have eap := isEdge_apex hX hC₁ ha hpV.2
  have eaq := isEdge_apex hX hC₁ ha hqV.2
  have eax := isEdge_apex hX hC₁ ha hxC.1
  have eay := isEdge_apex hX hC₁ ha hyC.1
  have ebp := isEdge_apex hX hC₂ hb hpV.2
  have ebq := isEdge_apex hX hC₂ hb hqV.2
  have ebx := isEdge_apex hX hC₂ hb hxC.1
  have eby := isEdge_apex hX hC₂ hb hyC.1
  have epq : IsEdge X p q := by
    have hM : PolytopeSet ((R : Set E) ∩ C) := (R.isFaceOf.inter C.isFaceOf).polytopeSet hX
    have hseg : (R : Set E) ∩ C = segment ℝ p q := by
      rw [← hM.convexHull_extremePoints, hRC, hpqV, convexHull_pair]
    exact isEdge_iff_isFaceOf_segment.2 ⟨hpq, hseg ▸ R.isFaceOf.inter C.isFaceOf⟩
  -- Step 3: the count
  obtain ⟨U, hU⟩ : ∃ U : Set E,
      U = {w ∈ extremePoints ℝ (R : Set E) | IsEdge X x w ∧ IsEdge X y w} := ⟨_, rfl⟩
  have hUfin : U.Finite :=
    (R.isFaceOf.polytopeSet hX).extremePoints_finite.subset fun w hw ↦ (hU ▸ hw).1
  have habU : ({a, b} : Set E) ⊆ U := by
    rw [hU]
    exact insert_subset ⟨haR, eax.symm, eay.symm⟩ (singleton_subset_iff.2 ⟨hbR, ebx.symm, eby.symm⟩)
  have hU2 := ncard_le_ncard habU hUfin
  rw [ncard_pair hab] at hU2
  have hf := natCard_edges_two_exterior hX h4 hR hxy hext
  rw [← hU, hR6] at hf
  have h10 := ten_le_natCard_edges_of_shared_base hX h4 h8 hQ₁ hQ₂ hne hS₁ hS₂ hC hC4 hC₁ hC₂ R hR
    hR6
  have hf19 : Nat.card {K : Face X // K.rank = 2} = 19 := by omega
  have hR10 : Nat.card {K : Face (R : Set E) // K.rank = 2} = 10 := by omega
  have hUab : U = {a, b} :=
    (eq_of_subset_of_ncard_le habU (by rw [ncard_pair hab]; omega) hUfin).symm
  refine ⟨h8', hf19, hR10, x, y, p, q, a, b, hxy, hext, hpV.1, hqV.1, haR, hbR, hpq, hpa, hpb, hqa,
    hqb, hab, epq, eap.symm, eaq.symm, ebp.symm, ebq.symm, hU ▸ hUab, fun eab ↦ ?_⟩
  -- `[a, b]` would be a sixth edge of `R` on `{p, q, a, b}`
  have hm : ∀ {v : E}, v ∈ extremePoints ℝ (R : Set E) → v ∈ (R : Set E) := fun h ↦
    extremePoints_subset h
  exact not_isEdge_of_natCard_edges_eq_ten (R.isFaceOf.polytopeSet hX)
    (Face.finrank_vectorSpan_of_rank_eq_add_one R hR) hR6 hR10 hpV.1 hqV.1 haR hbR hpq hpa hpb hqa
    hqb hab ((isEdge_face_iff R (hm hpV.1) (hm hqV.1)).2 epq)
    ((isEdge_face_iff R (hm hpV.1) (hm haR)).2 eap.symm)
    ((isEdge_face_iff R (hm hqV.1) (hm haR)).2 eaq.symm)
    ((isEdge_face_iff R (hm hpV.1) (hm hbR)).2 ebp.symm)
    ((isEdge_face_iff R (hm hqV.1) (hm hbR)).2 ebq.symm)
    ((isEdge_face_iff R (hm haR) (hm hbR)).2 eab)

end PolytopeSet

end KalaiD5
