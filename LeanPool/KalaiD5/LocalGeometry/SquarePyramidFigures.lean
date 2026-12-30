/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.SquarePyramid
public import LeanPool.KalaiD5.LocalGeometry.IncidenceLabels
public import LeanPool.KalaiD5.Counting.FigureEdge
public import LeanPool.KalaiD5.Rigidity.Induced

/-!
# Square-pyramid figures: the partner and the apex facet (Steps 1-3 of the apex argument)

Let `w` be a vertex of a four-polytope `X` with label `(α_w, β_w) = (1, 1)`: `w` lies in five edges
and in five facets of `X`.
* `PolytopeSet.exists_partner_of_label_eq_one` (Step 1): exactly one neighbour `p` of `w` has
  `δ_{wp} = 1`, and every other edge at `w` has defect `0`. This is the corner identity
  `2 β_w - α_w = ∑_{K ∋ w} δ_K = 1` (`two_mul_facetExcess_sub_degreeExcess`) with `δ ≥ 0`.
* `PolytopeSet.exists_apexFacet_of_label_eq_one` (Step 2): some facet `G ∋ w` contains exactly four
  neighbours of `w` but not the partner `p`, and every other facet through `w` contains `p`. The
  vertex figure `Y` at `w` (`exists_orderIso_Icc` for the faces `{w} ≤ X`) has five vertices and
  five facets; the vertex of `Y` of the edge `[w, w']` has degree `δ_{ww'} + 3`
  (`natCard_rank_ge_orderIso_Icc`, `natCard_facets_supset_edge_eq`), so that of `[w, p]` is the apex
  of the square pyramid `Y` (`exists_squarePyramid_base`), and `G` is the facet of the base of `Y`.
* `PolytopeSet.exists_apexFacet_base_of_label_eq_one` (Step 3): if moreover every facet of `X` has
  five vertices and five `2`-faces, then `w` is the apex of `G`: `V(G) = {w} ∪ V(B)` for a `2`-face
  `B ≤ G` with `w ∉ B`, and `V(B)` is the set of neighbours of `w` other than `p`. The degree of `w`
  in `G` is `4` (`natCard_edges_mem_eq_ncard_isEdge`, `isEdge_face_iff`), while the base vertices
  of the square pyramid `G` have degree `3`.

The partner and the apex facet are written inline; no definition is introduced.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

variable {w : E}

/-! ### Helpers -/

/-- A face of rank `2` of `X` through a vertex `w` is a segment `[w, w']` with `IsEdge X w w'`. -/
private theorem exists_isEdge_of_rank_eq_two (hX : PolytopeSet X) (hw : w ∈ extremePoints ℝ X)
    {K : Face X} (hK : K.rank = 2) (hwK : w ∈ (K : Set E)) :
    ∃ w', IsEdge X w w' ∧ (K : Set E) = segment ℝ w w' := by
  obtain ⟨a, -, b, -, -, hG⟩ := (Face.rank_eq_two_iff hX K).1 hK
  have hw' : w ∈ extremePoints ℝ (K : Set E) := by
    have h : extremePoints ℝ (K : Set E) = (K : Set E) ∩ extremePoints ℝ X :=
      K.isFaceOf.extremePoints_eq
    rw [h]
    exact ⟨hwK, hw⟩
  rw [hG, extremePoints_segment, mem_insert_iff, mem_singleton_iff] at hw'
  rcases hw' with rfl | rfl
  · exact ⟨b, ⟨K, hK, hG⟩, hG⟩
  · exact ⟨a, ⟨K, hK, hG.trans (segment_symm ℝ a w)⟩, hG.trans (segment_symm ℝ a w)⟩

/-- Two edges at `w` with the same segment have the same other endpoint. -/
private theorem eq_of_segment_eq {w' w'' : E} (h : IsEdge X w w')
    (hseg : segment ℝ w w' = segment ℝ w w'') : w' = w'' := by
  have hw' : w' ∈ extremePoints ℝ (segment ℝ w w'') := by
    rw [← hseg, extremePoints_segment]
    exact mem_insert_of_mem _ rfl
  rw [extremePoints_segment, mem_insert_iff, mem_singleton_iff] at hw'
  exact hw'.resolve_left (isEdge_iff_isFaceOf_segment.1 h).1.symm

/-- A vertex with `α_w = 1` has five neighbours. -/
private theorem ncard_isEdge_eq_five (hX : PolytopeSet X) (hw : w ∈ extremePoints ℝ X)
    (hα : degreeExcess X w = 1) : {w' | IsEdge X w w'}.ncard = 5 := by
  rw [← natCard_edges_mem_eq_ncard_isEdge hX hw]
  rw [degreeExcess] at hα
  omega

/-- A vertex with `α_w = 1` has four neighbours other than a given neighbour `p`. -/
private theorem ncard_isEdge_sdiff_eq_four (hX : PolytopeSet X) (hw : w ∈ extremePoints ℝ X)
    (hα : degreeExcess X w = 1) {p : E} (hwp : IsEdge X w p) :
    ({w' | IsEdge X w w'} \ {p}).ncard = 4 := by
  rw [ncard_sdiff_singleton_of_mem (s := {w' | IsEdge X w w'}) hwp, hX.ncard_isEdge_eq_five hw hα]

/-! ### Step 1: the partner -/

/-- **Step 1 of the square-pyramid apex argument** (the positive-defect partner): at a vertex `w`
of label `(1, 1)` of
a four-polytope, exactly one edge `[w, p]` has defect `δ_{wp} = 1`, and every other edge at `w` has
defect `0`. The corner identity gives `∑_{K ∋ w} δ_K = 2 β_w - α_w = 1`, a sum of nonnegative
integers. -/
theorem exists_partner_of_label_eq_one (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hw : w ∈ extremePoints ℝ X)
    (hα : degreeExcess X w = 1) (hβ : facetExcess X w = 1) :
    ∃ p, IsEdge X w p ∧ edgeDefect X (segment ℝ w p) = 1 ∧
      ∀ w', IsEdge X w w' → w' ≠ p → edgeDefect X (segment ℝ w w') = 0 := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)}
  set d : {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)} → ℤ := fun K ↦ edgeDefect X (K.val : Set E)
    with hd
  have hsum : ∑ K, d K = 1 := by
    have h := hX.two_mul_facetExcess_sub_degreeExcess h4 hw
    rw [hα, hβ, finsum_eq_sum_of_fintype] at h
    rw [← h]
    norm_num
  have hnn : ∀ K, 0 ≤ d K := fun K ↦ by
    obtain ⟨w', hww', hK⟩ := exists_isEdge_of_rank_eq_two hX hw K.property.1 K.property.2
    rw [hd]
    dsimp only
    rw [hK]
    exact hX.edgeDefect_nonneg h4 hw hww'
  -- some edge has positive defect
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, 0 < d K₀ := by
    by_contra! h
    have : ∑ K, d K = 0 := Finset.sum_eq_zero fun K _ ↦ le_antisymm (h K) (hnn K)
    omega
  -- it has defect `1`, and every other edge has defect `0`
  have hle : d K₀ ≤ 1 := hsum ▸ Finset.single_le_sum (fun K _ ↦ hnn K) (Finset.mem_univ K₀)
  have hpair : ∀ K, K ≠ K₀ → d K = 0 := fun K hK ↦ by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := d) (Finset.subset_univ {K, K₀})
      fun K _ _ ↦ hnn K
    rw [Finset.sum_pair hK, hsum] at h
    have := hnn K
    omega
  obtain ⟨p, hwp, hK₀p⟩ := exists_isEdge_of_rank_eq_two hX hw K₀.property.1 K₀.property.2
  refine ⟨p, hwp, ?_, fun w' hww' hw'p ↦ ?_⟩
  · have h : d K₀ = edgeDefect X (segment ℝ w p) := by rw [hd]; dsimp only; rw [hK₀p]
    omega
  · obtain ⟨hne, hseg⟩ := isEdge_iff_isFaceOf_segment.1 hww'
    let K : {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)} :=
      ⟨⟨segment ℝ w w', hseg⟩, (Face.rank_eq_two_iff_of_coe_eq_segment _ rfl).2 hne,
        left_mem_segment ℝ w w'⟩
    have hKK₀ : K ≠ K₀ := fun h ↦ hw'p (eq_of_segment_eq hww' (by
      rw [← hK₀p]
      exact congrArg (fun K : {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)} ↦ (K.val : Set E)) h))
    exact hpair K hKK₀

/-! ### Step 2: the apex facet -/

/-- **The vertex figure at `w`, facet by facet** (counting facets through the vertex figure): for a
vertex `w` of a four-polytope `X` there is a
three-polytope `Y` with one vertex per edge of `X` through `w`, a bijection `Φ` from the facets of
`X` through `w` onto the facets of `Y`, and, for every edge `[w, w']`, a vertex `y` of `Y` whose
degree is the number of facets of `X` containing `[w, w']` and which lies in `Φ G` iff `w' ∈ G`. -/
private theorem exists_vertexFigure_facets (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hw : w ∈ extremePoints ℝ X) :
    ∃ Y : Set E, PolytopeSet Y ∧ finrank ℝ (vectorSpan ℝ Y) = 3 ∧
      (extremePoints ℝ Y).ncard = Nat.card {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)} ∧
      ∃ Φ : {G : Face X // G.rank = 4 ∧ w ∈ (G : Set E)} ≃ {H : Face Y // H.rank = 3},
        ∀ w', IsEdge X w w' → ∃ y ∈ extremePoints ℝ Y,
          Nat.card {L : Face Y // L.rank = 2 ∧ y ∈ (L : Set E)} =
            Nat.card {G : Face X // G.rank = 4 ∧ segment ℝ w w' ⊆ (G : Set E)} ∧
          ∀ G, w' ∈ (G.val : Set E) ↔ y ∈ ((Φ G).val : Set E) := by
  let top : Face X := ⟨X, IsFaceOf.self hX.convex⟩
  let vf : Face X := ⟨{w}, convex_singleton _, isExtreme_singleton.2 hw⟩
  have hwX : w ∈ X := extremePoints_subset hw
  have hvf : vf ≤ top := singleton_subset_iff.2 hwX
  have hvfrk : vf.rank = 1 := (Face.rank_eq_one_iff hX vf).2 ⟨w, hw, rfl⟩
  obtain ⟨Y, hY, Ψ, hΨ⟩ := hX.exists_orderIso_Icc hvf
  have hrk : ∀ H : Set.Icc vf top, (Ψ H).rank + 1 = (H : Face X).rank := fun H ↦ by
    have := hΨ H
    rwa [hvfrk] at this
  -- the faces of `X` through `w` as elements of the interval `[{w}, X]`
  let toIcc : ∀ K : Face X, w ∈ (K : Set E) → Set.Icc vf top := fun K hK ↦
    ⟨K, singleton_subset_iff.2 hK, K.isFaceOf.isExtreme.subset⟩
  -- the dimension of `Y`
  have hY3 : finrank ℝ (vectorSpan ℝ Y) = 3 := by
    have htop : top.rank = 5 := by
      have := Face.rank_eq_finrank_vectorSpan_add_one top ⟨w, hwX⟩
      change top.rank = finrank ℝ (vectorSpan ℝ X) + 1 at this
      omega
    have hYtop : (Ψ ⟨top, hvf, le_rfl⟩).rank = 3 + 1 := by
      have := hrk ⟨top, hvf, le_rfl⟩
      change _ + 1 = top.rank at this
      omega
    have hYtopY : ((Ψ ⟨top, hvf, le_rfl⟩ : Face Y) : Set E) = Y := by
      refine subset_antisymm (Ψ _).isFaceOf.isExtreme.subset ?_
      let topY : Face Y := ⟨Y, IsFaceOf.self hY.convex⟩
      have : Ψ.symm topY ≤ ⟨top, hvf, le_rfl⟩ := (Ψ.symm topY).property.2
      have h2 : topY ≤ Ψ ⟨top, hvf, le_rfl⟩ := by
        simpa using Ψ.monotone this
      exact h2
    have := (Ψ ⟨top, hvf, le_rfl⟩).finrank_vectorSpan_of_rank_eq_add_one hYtop
    rwa [hYtopY] at this
  -- the faces of rank `k + 1` through `w` are the faces of rank `k` of `Y`
  let hcorr : ∀ k : ℕ, {K : Face X // K.rank = k + 1 ∧ w ∈ (K : Set E)} ≃
      {H : Face Y // H.rank = k} := fun k ↦
    let e₀ : {K : Face X // K.rank = k + 1 ∧ w ∈ (K : Set E)} ≃
        {H : Set.Icc vf top // H.val.rank = k + 1} :=
      { toFun := fun K ↦ ⟨toIcc K.val K.property.2, K.property.1⟩
        invFun := fun H ↦ ⟨H.val.val, H.property, H.val.property.1 rfl⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    e₀.trans (Equiv.subtypeEquiv Ψ.toEquiv fun H ↦ by
      have := hrk H
      change H.val.rank = k + 1 ↔ (Ψ H).rank = k
      omega)
  refine ⟨Y, hY, hY3, ?_, hcorr 3, fun w' hww' ↦ ?_⟩
  · rw [← hY.natCard_rank_eq_one]
    exact (Nat.card_congr (hcorr 1)).symm
  obtain ⟨hne, hseg⟩ := isEdge_iff_isFaceOf_segment.1 hww'
  let e : Set.Icc vf top := toIcc ⟨segment ℝ w w', hseg⟩ (left_mem_segment ℝ w w')
  have herk : (Ψ e).rank = 1 := by
    have h1 := hrk e
    have h2 : (e : Face X).rank = 2 := (Face.rank_eq_two_iff_of_coe_eq_segment _ rfl).2 hne
    omega
  obtain ⟨y, hy, hΨe⟩ := (Face.rank_eq_one_iff hY (Ψ e)).1 herk
  refine ⟨y, hy, ?_, fun G ↦ ?_⟩
  · calc Nat.card {L : Face Y // L.rank = 2 ∧ y ∈ (L : Set E)}
        = Nat.card {L : Face Y // L.rank = 2 ∧ Ψ e ≤ L} :=
          Nat.card_congr (Equiv.subtypeEquivRight fun L ↦ and_congr_right fun _ ↦ by
            change y ∈ (L : Set E) ↔ ((Ψ e : Face Y) : Set E) ⊆ L
            rw [hΨe, singleton_subset_iff])
      _ = Nat.card {K : Face X // K.rank = 2 + vf.rank ∧ (e : Face X) ≤ K ∧ K ≤ top} :=
          natCard_rank_ge_orderIso_Icc Ψ hΨ e 2
      _ = Nat.card {G : Face X // G.rank = 3 ∧ segment ℝ w w' ⊆ (G : Set E)} :=
          Nat.card_congr (Equiv.subtypeEquivRight fun K ↦ by
            change K.rank = 2 + vf.rank ∧ segment ℝ w w' ⊆ K ∧ (K : Set E) ⊆ X ↔
              K.rank = 3 ∧ segment ℝ w w' ⊆ K
            rw [hvfrk]
            exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, K.isFaceOf.isExtreme.subset⟩⟩)
      _ = _ := (hX.natCard_facets_supset_edge_eq h4 hww').symm
  · have hy : y ∈ ((Ψ (toIcc G.val G.property.2) : Face Y) : Set E) ↔ Ψ e ≤
        Ψ (toIcc G.val G.property.2) := by
      change _ ↔ ((Ψ e : Face Y) : Set E) ⊆ _
      rw [hΨe, singleton_subset_iff]
    change w' ∈ (G.val : Set E) ↔ y ∈ ((Ψ (toIcc G.val G.property.2) : Face Y) : Set E)
    rw [hy, Ψ.le_iff_le]
    change w' ∈ (G.val : Set E) ↔ segment ℝ w w' ⊆ (G.val : Set E)
    exact ⟨fun h ↦ G.val.isFaceOf.convex.segment_subset G.property.2 h,
      fun h ↦ h (right_mem_segment ℝ w w')⟩

/-- Steps 1-2 together: the partner `p` and a facet `G ∋ w` that misses `p`, contains every other
neighbour of `w`, and is the only facet through `w` without `p`. -/
private theorem exists_partner_apexFacet (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hw : w ∈ extremePoints ℝ X)
    (hα : degreeExcess X w = 1) (hβ : facetExcess X w = 1) :
    ∃ p, IsEdge X w p ∧ edgeDefect X (segment ℝ w p) = 1 ∧
      (∀ w', IsEdge X w w' → w' ≠ p → edgeDefect X (segment ℝ w w') = 0) ∧
      ∃ G : Face X, G.rank = 4 ∧ w ∈ (G : Set E) ∧ p ∉ (G : Set E) ∧
        (∀ w', IsEdge X w w' → w' ≠ p → w' ∈ (G : Set E)) ∧
        ∀ G' : Face X, G'.rank = 4 → w ∈ (G' : Set E) → G' ≠ G → p ∈ (G' : Set E) := by
  obtain ⟨p, hwp, hp1, hp0⟩ := hX.exists_partner_of_label_eq_one h4 hw hα hβ
  obtain ⟨Y, hY, hY3, hY0, Φ, hΦ⟩ := hX.exists_vertexFigure_facets h4 hw
  have hY5 : (extremePoints ℝ Y).ncard = 5 := by
    rw [degreeExcess] at hα
    omega
  have hYf : Nat.card {H : Face Y // H.rank = 3} = 5 := by
    rw [← Nat.card_congr Φ]
    rw [facetExcess] at hβ
    omega
  obtain ⟨B, a, hB3, -, hYB, haL, ha4, hb3⟩ := exists_squarePyramid_base hY hY3 hY5 hYf
  have hVB : extremePoints ℝ (B : Set E) = (B : Set E) ∩ extremePoints ℝ Y :=
    B.isFaceOf.extremePoints_eq
  have hYa : ∀ y ∈ extremePoints ℝ Y, y ≠ a → y ∈ (B : Set E) := fun y hy hya ↦ by
    by_contra hyB
    have : y ∈ extremePoints ℝ Y \ (B : Set E) := ⟨hy, hyB⟩
    rw [hYB] at this
    exact hya this
  have haB : a ∉ (B : Set E) := by
    have : a ∈ extremePoints ℝ Y \ (B : Set E) := hYB ▸ mem_singleton a
    exact this.2
  -- the vertex of `Y` of an edge `[w, w']` is the apex `a` iff `w' = p`, by the degrees
  have hdeg : ∀ w', IsEdge X w w' → ∀ y ∈ extremePoints ℝ Y,
      Nat.card {L : Face Y // L.rank = 2 ∧ y ∈ (L : Set E)} =
        Nat.card {G : Face X // G.rank = 4 ∧ segment ℝ w w' ⊆ (G : Set E)} →
      (y = a ↔ w' = p) := by
    intro w' hww' y hy hdy
    have hd : edgeDefect X (segment ℝ w w') =
        (Nat.card {L : Face Y // L.rank = 2 ∧ y ∈ (L : Set E)} : ℤ) - 3 := by
      rw [edgeDefect, hdy]
    constructor
    · rintro rfl
      by_contra hne
      have := hp0 w' hww' hne
      rw [ha4] at hd
      omega
    · rintro rfl
      by_contra hya
      have := (hb3 y (hVB ▸ ⟨hYa y hy hya, hy⟩)).1
      rw [this, hp1] at hd
      omega
  let G := Φ.symm ⟨B, hB3⟩
  obtain ⟨yp, hyp, hdyp, hmemp⟩ := hΦ p hwp
  have hypa : yp = a := (hdeg p hwp yp hyp hdyp).2 rfl
  subst hypa
  refine ⟨p, hwp, hp1, hp0, G.val, G.property.1, G.property.2, ?_, fun w' hww' hw'p ↦ ?_, ?_⟩
  · rw [hmemp G, Φ.apply_symm_apply]
    exact haB
  · obtain ⟨y, hy, hdy, hmem⟩ := hΦ w' hww'
    rw [hmem G, Φ.apply_symm_apply]
    exact hYa y hy fun h ↦ hw'p ((hdeg w' hww' y hy hdy).1 h)
  · intro G' hG'4 hwG' hG'G
    rw [hmemp ⟨G', hG'4, hwG'⟩]
    refine haL _ (Φ ⟨G', hG'4, hwG'⟩).property fun h ↦ hG'G ?_
    have : (⟨G', hG'4, hwG'⟩ : {G : Face X // G.rank = 4 ∧ w ∈ (G : Set E)}) = G := by
      rw [Equiv.eq_symm_apply]
      exact Subtype.ext h
    exact congrArg Subtype.val this

/-- **Step 2 of the square-pyramid apex argument** (the apex facet `F_w`): at a vertex `w` of label
`(1, 1)` of a
four-polytope, some facet `G ∋ w` contains exactly four neighbours of `w`; the partner `p` of `w`
(the neighbour with `δ_{wp} = 1`) is not in `G`, and every other facet through `w` contains `p`.
`G` corresponds to the base of the vertex figure at `w`, a square pyramid whose apex is the vertex
of the edge `[w, p]`. -/
theorem exists_apexFacet_of_label_eq_one (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hw : w ∈ extremePoints ℝ X)
    (hα : degreeExcess X w = 1) (hβ : facetExcess X w = 1) :
    ∃ G : Face X, G.rank = 4 ∧ w ∈ (G : Set E) ∧
      {w' | IsEdge X w w' ∧ w' ∈ (G : Set E)}.ncard = 4 ∧
      ∀ p, IsEdge X w p → edgeDefect X (segment ℝ w p) = 1 → p ∉ (G : Set E) ∧
        ∀ G' : Face X, G'.rank = 4 → w ∈ (G' : Set E) → G' ≠ G → p ∈ (G' : Set E) := by
  obtain ⟨p, hwp, -, hp0, G, hG4, hwG, hpG, hnG, hG'⟩ :=
    hX.exists_partner_apexFacet h4 hw hα hβ
  refine ⟨G, hG4, hwG, ?_, fun q hq hq1 ↦ ?_⟩
  · have hset : {w' | IsEdge X w w' ∧ w' ∈ (G : Set E)} = {w' | IsEdge X w w'} \ {p} := by
      ext w'
      simp only [mem_ofPred_eq, mem_sdiff, mem_singleton_iff]
      exact ⟨fun h ↦ ⟨h.1, fun h' ↦ hpG (h' ▸ h.2)⟩, fun h ↦ ⟨h.1, hnG w' h.1 h.2⟩⟩
    rw [hset, hX.ncard_isEdge_sdiff_eq_four hw hα hwp]
  · obtain rfl : q = p := by
      by_contra h
      rw [hp0 q hq h] at hq1
      exact zero_ne_one hq1
    exact ⟨hpG, hG'⟩

/-! ### Step 3: the base of the apex facet -/

/-- **Step 3 of the square-pyramid apex argument** (`w` is the apex of `F_w`): if every facet of
the four-polytope `X`
has five vertices and five `2`-faces (H1), then at a vertex `w` of label `(1, 1)` there are a facet
`G` and a `2`-face `B ≤ G` with `w ∉ B` and `V(G) = {w} ∪ V(B)`, such that `V(B)` is the set of
neighbours of `w` other than its partner `p`, and every facet through `w` other than `G` contains
`p`. The degree of `w` in `G` is `4`, while every vertex of the base of the square pyramid `G` has
degree `3`. -/
theorem exists_apexFacet_base_of_label_eq_one (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hw : w ∈ extremePoints ℝ X)
    (hα : degreeExcess X w = 1) (hβ : facetExcess X w = 1)
    (hfac : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard = 5 ∧
      Nat.card {K : Face (G : Set E) // K.rank = 3} = 5) :
    ∃ (G B : Face X), G.rank = 4 ∧ B.rank = 3 ∧ B ≤ G ∧ w ∉ (B : Set E) ∧
      extremePoints ℝ (G : Set E) = insert w (extremePoints ℝ (B : Set E)) ∧
      ∀ p, IsEdge X w p → edgeDefect X (segment ℝ w p) = 1 →
        (extremePoints ℝ (B : Set E) = {w' | IsEdge X w w'} \ {p} ∧
          ∀ G' : Face X, G'.rank = 4 → w ∈ (G' : Set E) → G' ≠ G → p ∈ (G' : Set E)) := by
  obtain ⟨p, hwp, -, hp0, G, hG4, hwG, hpG, hnG, hG'⟩ :=
    hX.exists_partner_apexFacet h4 hw hα hβ
  have hGpoly : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  have hG3 : finrank ℝ (vectorSpan ℝ (G : Set E)) = 3 := G.finrank_vectorSpan_of_rank_eq_add_one hG4
  obtain ⟨hG5, hGf⟩ := hfac G hG4
  obtain ⟨B, a, hB3, -, hGB, -, -, hb3⟩ := exists_squarePyramid_base hGpoly hG3 hG5 hGf
  have hVG : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ X :=
    G.isFaceOf.extremePoints_eq
  have hVB : extremePoints ℝ (B : Set E) = (B : Set E) ∩ extremePoints ℝ (G : Set E) :=
    B.isFaceOf.extremePoints_eq
  have hwV : w ∈ extremePoints ℝ (G : Set E) := hVG ▸ ⟨hwG, hw⟩
  -- the neighbours of `w` in `G` are its neighbours other than `p`
  have hNG : {w' | IsEdge (G : Set E) w w'} = {w' | IsEdge X w w'} \ {p} := by
    ext w'
    simp only [mem_ofPred_eq, mem_sdiff, mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ (isEdge_face_iff G hwG (hnG w' h.1 h.2)).2 h.1⟩
    have hw'G := h.mem_and_mem.2
    exact ⟨(isEdge_face_iff G hwG hw'G).1 h, fun h' ↦ hpG (h' ▸ hw'G)⟩
  -- `w` has degree `4` in `G`, so it is not on the base, where the degrees are `3`
  have hdegw : Nat.card {L : Face (G : Set E) // L.rank = 2 ∧ w ∈ (L : Set E)} = 4 := by
    rw [natCard_edges_mem_eq_ncard_isEdge hGpoly hwV, hNG, hX.ncard_isEdge_sdiff_eq_four hw hα hwp]
  have hwB : w ∉ (B : Set E) := fun h ↦ by
    have := (hb3 w (hVB ▸ ⟨h, hwV⟩)).1
    omega
  have hVGB : extremePoints ℝ (G : Set E) = insert w (extremePoints ℝ (B : Set E)) := by
    have ha : w = a := by
      have : w ∈ extremePoints ℝ (G : Set E) \ (B : Set E) := ⟨hwV, hwB⟩
      rwa [hGB] at this
    ext x
    rw [mem_insert_iff, hVB, mem_inter_iff]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · by_cases hxB : x ∈ (B : Set E)
      · exact Or.inr ⟨hxB, hx⟩
      · have : x ∈ extremePoints ℝ (G : Set E) \ (B : Set E) := ⟨hx, hxB⟩
        rw [hGB, ← ha] at this
        exact Or.inl this
    · rintro (rfl | h)
      · exact hwV
      · exact h.2
  refine ⟨G, G.ofFace B, hG4, hB3, B.isFaceOf.isExtreme.subset, hwB, hVGB, fun q hq hq1 ↦ ?_⟩
  obtain rfl : q = p := by
    by_contra h
    rw [hp0 q hq h] at hq1
    exact zero_ne_one hq1
  refine ⟨?_, hG'⟩
  -- `V(B) = V(G) \ {w}`, which contains the four neighbours of `w` other than `p`
  have hBw : extremePoints ℝ (B : Set E) = extremePoints ℝ (G : Set E) \ {w} := by
    rw [hVGB, insert_sdiff_self_of_notMem fun h ↦ hwB (extremePoints_subset h)]
  change extremePoints ℝ (B : Set E) = _
  rw [hBw]
  symm
  refine eq_of_subset_of_ncard_le (fun w' hw' ↦ ?_) ?_ (hGpoly.extremePoints_finite.sdiff)
  · obtain ⟨hww', hw'p⟩ := hw'
    refine ⟨hVG ▸ ⟨hnG w' hww' hw'p, hww'.mem_extremePoints_right⟩, ?_⟩
    exact fun h ↦ (isEdge_iff_isFaceOf_segment.1 hww').1 (mem_singleton_iff.1 h).symm
  · rw [ncard_sdiff_singleton_of_mem hwV, hG5, hX.ncard_isEdge_sdiff_eq_four hw hα hwp]

end PolytopeSet

end KalaiD5
