/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.Stacking.Counts
public import LeanPool.KalaiD5.Geometry.Stacking.UnstackFacets
public import LeanPool.KalaiD5.LocalGeometry.IncidenceLabels
public import LeanPool.KalaiD5.LocalGeometry.PrismMates
public import LeanPool.KalaiD5.LocalGeometry.PrismPacket
public import LeanPool.KalaiD5.LocalGeometry.SmallPieces

/-!
# A full prism packet at eight vertices is a stacking on type L

Let `X` be a polytope of dimension `4` with eight vertices and charge at most `3`, and `R` a facet
of the type of the prism `Δ₂ × Δ₁` whose three squares lie in facets `G ≠ R` with five vertices
(`hpack`, the five-vertex form of a full prism packet). By `exists_apex_of_prismPacket` (Steps 1, 2
and 5), `V(X) \ R = {a, w}`, `a` is adjacent to all of `V(R)` and is the apex of every
mate `G` of a square `Q` (`V(G) = V(Q) ⊔ {a}`), and `w` lies in exactly four edges, three of them to
the set `U = N(w) ∩ V(R)`. Write `V(F)` for `extremePoints ℝ (F : Set E)`.
* The trace of a facet `G ∋ w` on `R` (`G ∩ R`, a face of `R` with `V(G ∩ R) = V(G) ∩ R`) with at
  least three vertices is a triangle of `R`: it is a proper face of `R` (as `w ∉ R`), so of rank `3`
  by `Face.rank_strictMono` and `Face.ncard_extremePoints_le_two`; and not a square, whose mate has
  the vertices `V(Q) ⊔ {a} ∌ w`.
* Step 6: `α_w = 0`, so `β_w = 0` (`facetExcess_eq_zero_of_degreeExcess_eq_zero`): `w` lies
  in four facets; and `δ_{wa} = 0` (`edgeDefect_nonneg` with `edgeDefect_le_degreeExcess`,
  the incidence identities lemma (a)): the edge `[w, a]` lies in three facets. A facet contains
  `[w, a]` iff it contains `w` and `a`, so some facet `G₀ ∋ w` omits `a`. Its trace `T'` on `R` is a
  triangle, `V(G₀) = V(T') ⊔ {w}`, `G₀` is a tetrahedron, so `w` is adjacent to `V(T')`
  (`isEdge_of_ncard_extremePoints_eq`) and `U = V(T')`.
* Step 7: every facet `G ∋ w` has `4 = dim G + 1` vertices, so it is a simplex
  (`exists_affineSimplex_of_ncard_extremePoints_eq`). If `a ∉ G`, its trace on `R` is a
  triangle as for `G₀`. If `a ∈ G`, its trace `T` on `R` has at most two vertices: otherwise `T` is
  a triangle of `R`, a level of the labelling of `CombEquiv.exists_prism_labelling_triangles`. If
  `T` is the level of `T'`, then `V(G₀) ⊆ G`, so `G₀ = G` (`Face.rank_strictMono`),
  against `a ∈ G`. Otherwise `V(T) ∩ V(T') = ∅` and the only neighbour of `w` in `G` is `a`,
  against the minimum degree `3` of the `3`-polytope `G` (`finrank_le_natCard_edges_mem`).
* Step 8: `isStacking_of_simple_vertex` unstacks `w`: `X` is obtained from
  `Y = conv (V(X) \ {w})` by stacking `w`. `Y` has dimension `4`
  (`IsStacking.finrank_vectorSpan_eq`), seven vertices (`IsStacking.ncard_extremePoints`) and
  `f₁(X) - 4 = 15` edges
  (`IsStacking.natCard_rank_eq` at `k = 2`, with `f₁(X) = 9 + 6 + 3 + 1` from
  `natCard_edges_two_exterior`), so `charge Y = 1` and `Y` has type E or L
  (`PolytopeSet.combEquiv_of_charge_eq_one`). Type E, `pyr² (Δ₁ × Δ₁)`, has six vertices
  (`CombEquiv.natCard_rank_eq`, `ncard_extremePoints_pyrModel_simplexModel_prod`), so `Y` has type
  L, `pyr¹ (Δ₂ × Δ₁)`. No pyramid recognition is needed.

One may read `δ_{wa} = 0` from the corner identity (`two_mul_facetExcess_sub_degreeExcess`);
here the bound `δ_{wa} ≤ α_w = 0` of part (a) of the same lemma gives it directly.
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

/-- The vertices of the intersection of two faces `G, R` of `P` are the vertices of `P` in both. -/
private theorem mem_extremePoints_inter {P : Set E} {G R : Face P} {w : E} :
    w ∈ extremePoints ℝ ((G : Set E) ∩ R) ↔
      w ∈ (G : Set E) ∧ w ∈ (R : Set E) ∧ w ∈ extremePoints ℝ P := by
  have h : extremePoints ℝ ((G : Set E) ∩ R) = ((G : Set E) ∩ R) ∩ extremePoints ℝ P :=
    (G.isFaceOf.inter R.isFaceOf).extremePoints_eq
  rw [h]
  exact and_assoc

/-- A face's vertices are its vertices in the trace on `R` or one of the two outside vertices. -/
private theorem extremePoints_subset_insert_insert {R G : Face X} {a w : E}
    (hext : extremePoints ℝ X \ (R : Set E) = {a, w}) :
    extremePoints ℝ (G : Set E) ⊆ insert a (insert w (extremePoints ℝ ((G : Set E) ∩ R))) := by
  intro v hv
  obtain ⟨hvG, hvX⟩ := mem_extremePoints_face.1 hv
  by_cases hvR : v ∈ (R : Set E)
  · exact Or.inr (Or.inr (mem_extremePoints_inter.2 ⟨hvG, hvR, hvX⟩))
  · have hv' : v ∈ extremePoints ℝ X \ (R : Set E) := ⟨hvX, hvR⟩
    rw [hext] at hv'
    rcases hv' with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- A rank-four face has at least four vertices. -/
private theorem four_le_ncard_extremePoints_of_rank_four (hX : PolytopeSet X) (G : Face X)
    (hG : G.rank = 4) : 4 ≤ (extremePoints ℝ (G : Set E)).ncard := by
  have h : finrank ℝ (vectorSpan ℝ (G : Set E)) + 1 ≤ (extremePoints ℝ (G : Set E)).ncard :=
    (G.isFaceOf.polytopeSet hX).finrank_vectorSpan_add_one_le_ncard
      (G.nonempty_of_rank_eq_add_one (k := 3) hG)
  rwa [G.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hG] at h

/-- A four-dimensional polytope of charge one with seven vertices has type L: it has type E or L,
and type E has six vertices. -/
private theorem combEquiv_typeL_of_charge_eq_one {Y : Set E} (hY : PolytopeSet Y)
    (hY4 : finrank ℝ (vectorSpan ℝ Y) = 4) (hcY : charge Y = 1)
    (hY7 : (extremePoints ℝ Y).ncard = 7) :
    CombEquiv Y (pyrModel 1 (simplexModel 2 ×ˢ simplexModel 1)) := by
  rcases hY.combEquiv_of_charge_eq_one hY4 hcY (by omega) with hE | hL
  · exfalso
    have hM : PolytopeSet (pyrModel 2 (simplexModel 1 ×ˢ simplexModel 1)) :=
      polytopeSet_pyrModel ((polytopeSet_simplexModel 1).prod (polytopeSet_simplexModel 1)) 2
    have h1 := hE.natCard_rank_eq hY hM 1
    rw [hY.natCard_rank_eq_one, hM.natCard_rank_eq_one,
      ncard_extremePoints_pyrModel_simplexModel_prod] at h1
    omega
  · exact hL

/-- **Part (c), Steps 6-8**. Let `X` be a polytope of dimension `4` with
eight vertices and charge at most `3`, and `R` a facet of the type of the prism `Δ₂ × Δ₁` such that
every square `Q` of `R` (a face of rank `3` with four vertices) lies in a facet `G ≠ R` with five
vertices (the five-vertex form of a full prism packet, the full prism packet definition). Then `X`
is obtained by stacking a vertex `w` on a facet `G` of a polytope `Y` of type L,
`pyr¹ (Δ₂ × Δ₁)`. -/
theorem exists_isStacking_of_prismPacket (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h8 : (extremePoints ℝ X).ncard = 8)
    (hu : charge X ≤ 3) {R : Face X} (hR : R.rank = 4)
    (hRP : CombEquiv (R : Set E) (simplexModel 2 ×ˢ simplexModel 1))
    (hpack : ∀ Q : Face X, Q.rank = 3 → (extremePoints ℝ (Q : Set E)).ncard = 4 → Q ≤ R →
      ∃ G : Face X, G.rank = 4 ∧ Q ≤ G ∧ G ≠ R ∧ (extremePoints ℝ (G : Set E)).ncard = 5) :
    ∃ (Y G : Set E) (w : E), IsStacking X Y G w ∧
      CombEquiv Y (pyrModel 1 (simplexModel 2 ×ˢ simplexModel 1)) := by
  obtain ⟨a, w, haw, hext, haR, hall, hdeg, hU⟩ :=
    hX.exists_apex_of_prismPacket h4 h8 hu hR hRP hpack
  have hRpoly : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  obtain ⟨-, hR6, hR9, -, h34, -, -⟩ := hRP.prism_faces hRpoly
  have := hX.finite_face
  have ha : a ∈ extremePoints ℝ X \ (R : Set E) := by rw [hext]; exact Or.inl rfl
  have hw : w ∈ extremePoints ℝ X \ (R : Set E) := by rw [hext]; exact Or.inr rfl
  have hwa : IsEdge X w a := (isEdge_of_two_exterior hX h4 hR haw hext).symm
  have hVR : ∀ {r : E}, r ∈ (R : Set E) → r ∈ extremePoints ℝ X → r ∈ extremePoints ℝ (R : Set E) :=
    fun hr hrX ↦ mem_extremePoints_face.2 ⟨hr, hrX⟩
  have hVG (G : Face X) := extremePoints_subset_insert_insert (G := G) hext
  have hG4 := four_le_ncard_extremePoints_of_rank_four hX
  -- the trace on `R` of a facet through `w` with three vertices is a triangle of `R`
  have htrace : ∀ G : Face X, G.rank = 4 → w ∈ (G : Set E) →
      3 ≤ (extremePoints ℝ ((G : Set E) ∩ R)).ncard →
      ∃ C : Face (R : Set E), (C : Set E) = (G : Set E) ∩ R ∧ C.rank = 3 ∧
        (extremePoints ℝ (C : Set E)).ncard = 3 := by
    intro G hG hwG h3
    let C : Face (R : Set E) :=
      ⟨(G : Set E) ∩ R, (G.isFaceOf.inter R.isFaceOf).of_subset R.isFaceOf inter_subset_right⟩
    have hGR : G ≠ R := fun h ↦ hw.2 (h ▸ hwG)
    have hCR : R.ofFace C < R := by
      refine lt_of_le_of_ne (fun x hx ↦ hx.2) fun h ↦ hGR ?_
      have hRG : R ≤ G := fun x hx ↦ by
        have hx' : x ∈ ((R.ofFace C : Face X) : Set E) := by rw [h]; exact hx
        exact hx'.1
      by_contra hne
      have := Face.rank_strictMono hX (lt_of_le_of_ne hRG (Ne.symm hne))
      omega
    have hClt := Face.rank_strictMono hX hCR
    rw [Face.rank_ofFace] at hClt
    have hC3 : C.rank = 3 := by
      by_contra hne
      have := Face.ncard_extremePoints_le_two hRpoly C (by omega)
      change (extremePoints ℝ ((G : Set E) ∩ R)).ncard ≤ 2 at this; omega
    refine ⟨C, rfl, hC3, ?_⟩
    rcases h34 C hC3 with h | h
    · exact h
    · exfalso
      have hGQ := hall (R.ofFace C) G hC3 h (fun x hx ↦ hx.2) hG (fun x hx ↦ hx.1) hGR
      have hwV : w ∈ extremePoints ℝ (G : Set E) := mem_extremePoints_face.2 ⟨hwG, hw.1⟩
      rw [hGQ] at hwV
      rcases hwV with h' | h'
      · exact haw h'.symm
      · exact hw.2 (mem_extremePoints_face.1 h').1.2
  -- Step 6: `α_w = 0`, so `w` lies in four facets and `[w, a]` in three
  have hα : degreeExcess X w = 0 := by rw [degreeExcess, hdeg]; norm_num
  have hβ := hX.facetExcess_eq_zero_of_degreeExcess_eq_zero h4 hw.1 hα
  have hδ : edgeDefect X (segment ℝ w a) = 0 :=
    le_antisymm (hα ▸ hX.edgeDefect_le_degreeExcess h4 hw.1 hwa) (hX.edgeDefect_nonneg h4 hw.1 hwa)
  rw [facetExcess, sub_eq_zero] at hβ
  rw [edgeDefect, sub_eq_zero] at hδ
  -- so some facet `G₀` through `w` omits `a`
  obtain ⟨G₀, hG₀, hwG₀, haG₀⟩ :
      ∃ G : Face X, G.rank = 4 ∧ w ∈ (G : Set E) ∧ a ∉ (G : Set E) := by
    by_contra! hcon
    have hle := Nat.card_le_card_of_injective
      (fun G : {G : Face X // G.rank = 4 ∧ w ∈ (G : Set E)} ↦
        (⟨G.val, G.property.1,
            G.val.isFaceOf.convex.segment_subset G.property.2
                (hcon G.val G.property.1 G.property.2)⟩ :
          {G : Face X // G.rank = 4 ∧ segment ℝ w a ⊆ G}))
      fun G G' h ↦ Subtype.ext
        (congrArg (fun K : {G : Face X // G.rank = 4 ∧ segment ℝ w a ⊆ G} ↦ K.val) h)
    have h1 : (Nat.card {G : Face X // G.rank = 4 ∧ w ∈ (G : Set E)} : ℤ) ≤
        Nat.card {G : Face X // G.rank = 4 ∧ segment ℝ w a ⊆ G} := by exact_mod_cast hle
    rw [hβ, hδ] at h1
    norm_num at h1
  have hG₀poly : PolytopeSet (G₀ : Set E) := G₀.isFaceOf.polytopeSet hX
  have hwG₀' : w ∈ extremePoints ℝ (G₀ : Set E) := mem_extremePoints_face.2 ⟨hwG₀, hw.1⟩
  have hVG₀ : extremePoints ℝ (G₀ : Set E) ⊆ insert w (extremePoints ℝ ((G₀ : Set E) ∩ R)) :=
    fun v hv ↦ (hVG G₀ hv).resolve_left fun h ↦ haG₀ (h ▸ (mem_extremePoints_face.1 hv).1)
  have hfin : ∀ G : Face X, (extremePoints ℝ ((G : Set E) ∩ R)).Finite := fun G ↦
    hX.extremePoints_finite.subset fun v hv ↦ (mem_extremePoints_inter.1 hv).2.2
  -- its trace `T'` on `R` is a triangle, and `G₀` is a tetrahedron on `V(T') ⊔ {w}`
  have hG₀4 := hG4 G₀ hG₀
  have hle₀ := (ncard_le_ncard hVG₀ ((hfin G₀).insert w)).trans (ncard_insert_le _ _)
  obtain ⟨T', hT'G₀, hT', hT'3⟩ := htrace G₀ hG₀ hwG₀ (by omega)
  rw [← hT'G₀] at hVG₀ hle₀
  have hG₀4' : (extremePoints ℝ (G₀ : Set E)).ncard =
      finrank ℝ (vectorSpan ℝ (G₀ : Set E)) + 1 := by
    rw [G₀.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hG₀]
    omega
  -- `w` is adjacent to the vertices of `T'`, so `U = V(T')`
  have hT'U : extremePoints ℝ (T' : Set E) ⊆ {r ∈ extremePoints ℝ (R : Set E) | IsEdge X w r} := by
    intro t ht
    have ht' : t ∈ extremePoints ℝ ((G₀ : Set E) ∩ R) := hT'G₀ ▸ ht
    obtain ⟨htG₀, htR, htX⟩ := mem_extremePoints_inter.1 ht'
    refine ⟨hVR htR htX, (isEdge_face_iff G₀ hwG₀ htG₀).1 ?_⟩
    exact hG₀poly.isEdge_of_ncard_extremePoints_eq hG₀4' hwG₀'
      (mem_extremePoints_face.2 ⟨htG₀, htX⟩) fun h ↦ hw.2 (h ▸ htR)
  have hUT' : {r ∈ extremePoints ℝ (R : Set E) | IsEdge X w r} = extremePoints ℝ (T' : Set E) :=
    (eq_of_subset_of_ncard_le hT'U (by rw [hU, hT'3])
      (hRpoly.extremePoints_finite.subset (sep_subset _ _))).symm
  -- Step 7: every facet through `w` has four vertices
  obtain ⟨ι, hinj, -, -, -, htri⟩ := hRP.exists_prism_labelling_triangles hRpoly
  obtain ⟨m', hm'⟩ := htri T' hT' hT'3
  have hfacet : ∀ G : Face X, G.rank = 4 → w ∈ (G : Set E) →
      (extremePoints ℝ (G : Set E)).ncard = 4 := by
    intro G hG hwG
    have hGpoly : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
    have hwG' : w ∈ extremePoints ℝ (G : Set E) := mem_extremePoints_face.2 ⟨hwG, hw.1⟩
    have hG4' := hG4 G hG
    by_cases haG : a ∈ (G : Set E)
    · -- the trace of `G` on `R` has at most two vertices
      have h2 : (extremePoints ℝ ((G : Set E) ∩ R)).ncard ≤ 2 := by
        by_contra! h
        obtain ⟨T, hTG, hT, hT3⟩ := htrace G hG hwG h
        obtain ⟨m, hm⟩ := htri T hT hT3
        by_cases hmm : m = m'
        · -- `T = T'`: then `G₀ ⊆ G`, so `G₀ = G`, against `a ∈ G`
          rw [hmm, ← hm', hTG] at hm
          have hsub : G₀ ≤ G := by
            change (G₀ : Set E) ⊆ G
            rw [← hG₀poly.convexHull_extremePoints]
            refine convexHull_min (fun v hv ↦ ?_) G.isFaceOf.convex
            rcases hVG₀ hv with h | h
            · exact h ▸ hwG
            · rw [← hm] at h
              exact (mem_extremePoints_inter.1 h).1
          have hG₀G : G₀ = G := by
            by_contra hne
            have := Face.rank_strictMono hX (lt_of_le_of_ne hsub hne)
            omega
          exact haG₀ (hG₀G ▸ haG)
        · -- `V(T) ∩ V(T') = ∅`: `a` is the only neighbour of `w` in `G`
          have hN : {z | IsEdge (G : Set E) w z} ⊆ {a} := fun z hz => by
            have hzV := IsEdge.mem_extremePoints_right hz
            have hwz := (isEdge_face_iff G hwG (mem_extremePoints_face.1 hzV).1).1 hz
            rcases hVG G hzV with h | h | h
            · exact h
            · exact absurd h.symm (isEdge_iff_isFaceOf_segment.1 hz).1
            · exfalso
              obtain ⟨-, hzR, hzX⟩ := mem_extremePoints_inter.1 h
              have hz' : z ∈ extremePoints ℝ (T' : Set E) := by
                rw [← hUT']
                exact ⟨hVR hzR hzX, hwz⟩
              rw [← hTG, hm] at h
              rw [hm'] at hz'
              obtain ⟨p, hp, rfl⟩ := h
              obtain ⟨q, hq, hpq⟩ := hz'
              have hp' : p.2 = m := hp
              have hq' : q.2 = m' := hq
              exact hmm (hp'.symm.trans ((congrArg Prod.snd (hinj hpq)).symm.trans hq'))
          have hdegG := hGpoly.finrank_le_natCard_edges_mem hwG'
          rw [G.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hG,
            hGpoly.natCard_edges_mem_eq_ncard_isEdge hwG'] at hdegG
          have := (ncard_le_ncard hN (finite_singleton a)).trans (ncard_singleton a).le
          omega
      have := (ncard_le_ncard (hVG G) (((hfin G).insert w).insert a)).trans
        ((ncard_insert_le _ _).trans (Nat.add_le_add_right (ncard_insert_le _ _) 1))
      omega
    · have hVG' : extremePoints ℝ (G : Set E) ⊆ insert w (extremePoints ℝ ((G : Set E) ∩ R)) :=
        fun v hv ↦ (hVG G hv).resolve_left fun h ↦ haG (h ▸ (mem_extremePoints_face.1 hv).1)
      have hle := (ncard_le_ncard hVG' ((hfin G).insert w)).trans (ncard_insert_le _ _)
      obtain ⟨T, hTG, -, hT3⟩ := htrace G hG hwG (by omega)
      rw [← hTG, hT3] at hle; omega
  -- Step 8: unstack `w`; the remaining polytope `Y` has seven vertices and fifteen edges
  have hns : (extremePoints ℝ X).ncard ≠ finrank ℝ (vectorSpan ℝ X) + 1 := by
    rw [h8, h4]; norm_num
  have hsimple : Nat.card {G : Face X // G.rank = 2 ∧ w ∈ (G : Set E)} =
      finrank ℝ (vectorSpan ℝ X) := by
    rw [hdeg, h4]
  have hstar : ∀ G : Face X, G.rank = finrank ℝ (vectorSpan ℝ X) → w ∈ (G : Set E) →
      ∃ (m : ℕ) (s : Affine.Simplex ℝ E m), (G : Set E) = s.closedInterior := by
    intro G hG hwG
    rw [h4] at hG
    have hGpoly : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
    have hn : (extremePoints ℝ (G : Set E)).ncard =
        finrank ℝ (vectorSpan ℝ (G : Set E)) + 1 := by
      rw [hfacet G hG hwG, G.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hG]
    obtain ⟨s, -, hs⟩ := hGpoly.exists_affineSimplex_of_ncard_extremePoints_eq hn
    exact ⟨_, s, hs.symm⟩
  have hst := isStacking_of_simple_vertex hX hns hw.1 hsimple hstar
  set Y := convexHull ℝ (extremePoints ℝ X \ {w})
  refine ⟨Y, _, w, hst, ?_⟩
  have hY := hst.polytopeSet
  have hY4 : finrank ℝ (vectorSpan ℝ Y) = 4 := hst.finrank_vectorSpan_eq.symm.trans h4
  have hY7 := hst.ncard_extremePoints (by omega)
  have hf1 := hst.natCard_rank_eq 2
  rw [hY4] at hf1
  norm_num at hf1
  -- `f₁(X) = 9 + 6 + 3 + 1` (the two exterior lemma (f))
  have hcount := natCard_edges_two_exterior hX h4 hR haw hext
  have hUaw : {r ∈ extremePoints ℝ (R : Set E) | IsEdge X a r ∧ IsEdge X w r} =
      {r ∈ extremePoints ℝ (R : Set E) | IsEdge X w r} := by
    ext r
    exact ⟨fun ⟨hr, _, hwr⟩ ↦ ⟨hr, hwr⟩, fun ⟨hr, hwr⟩ ↦ ⟨hr, haR r hr, hwr⟩⟩
  rw [hUaw, hU, hR9, hR6] at hcount
  have hcY : charge Y = 1 := by
    unfold charge
    rw [hcount] at hf1
    omega
  exact combEquiv_typeL_of_charge_eq_one hY hY4 hcY (by omega)

end PolytopeSet

end KalaiD5
