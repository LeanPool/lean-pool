/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.ApexEdges
public import LeanPool.KalaiD5.LocalGeometry.IncidenceLabels
public import LeanPool.KalaiD5.LocalGeometry.TwoExteriorCounts

/-!
# Two polygonal pyramids

Let `X` be a polytope of dimension `4` with `k + 3` vertices, `k ≥ 5`, and at most `3k + 5` edges;
let `G₁ ≠ G₂` be facets with `k + 1` vertices and `B₁ ≤ G₁`, `B₂ ≤ G₂` faces of rank `3` with `k`
vertices (two pyramid facets over `k`-gons). Write `V(F)` for `extremePoints ℝ (F : Set E)` and
`f_1` for the number of faces of rank `2`. `PolytopeSet.natCard_edges_eq_of_polygon_pyramids`:
`f_1(X) = 3k + 5`, `B₁ = B₂ = G₁ ∩ G₂`, and the apices (the vertices of `G₁`, `G₂` outside the
base) are adjacent. The proof follows Steps 1-5 below.
* Step 1 (`exists_apex`): `V(G_i) \ B_i = {p_i}`. By the apex edges lemma (b), (c) in the
  `3`-polytope `G_i`, `p_i` is adjacent to every vertex of `B_i` and every face of `X` inside `G_i`
  other than `G_i` and `B_i` has at most three vertices; and `f_1(G_i) ≥ 2k`
  (`two_mul_le_natCard_edges`, a degree sum in `G_i`).
* Step 2 (`inter_eq_base`): `G₁ ∩ G₂` has at least `k - 1 ≥ 4` vertices, so it is `B₁`, and in the
  same way `B₂`. The vertices of `X` outside `G₁` are `q = p₂` and one more vertex `w`.
* Step 3: by the two exterior lemma (f) for `G₁` (`natCard_edges_two_exterior`),
  `f_1(X) = f_1(G₁) + (k + 1) + |U| + 1`, and every neighbour of `w` other than `p = p₁` and `q`
  lies in `U`; so `f_1(X) ≥ 3k + deg w`, and `f_1(X) ≥ 3k + 1 + deg w` if `[p, q]` is an edge.
* Step 4: if `[p, q]` is not an edge, then `[p, w]` is (the two exterior lemma (b),
  `isEdge_exterior_of_mem`), and every facet `H ≠ G₁` at `p` contains `[p, w]`: `p` has at least
  three neighbours in `H`, at most two of them in `B₁`. So the facets at `p` are `G₁` and the
  facets containing `segment ℝ p w`, and `β_p = δ_{pw}`. The corner identity gives
  `δ_{pw} ≥ α_p ≥ k - 3 ≥ 2`, against `δ_{pw} ≤ α_w ≤ 1` (`edgeDefect_le_degreeExcess`).
* Step 5: `deg w ≥ 4` gives `f_1(X) ≥ 3k + 5`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- The vertices of a face `G` of `X` are the vertices of `X` in `G`. -/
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

/-- The defect of an edge `[a, b]` is at most `2 β_a - α_a` (the corner identity, all the other
edge defects at `a` being nonnegative; the incidence identities lemma (a), (c)). -/
private theorem edgeDefect_le_two_mul_facetExcess_sub (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {a b : E} (ha : a ∈ extremePoints ℝ X)
    (hab : IsEdge X a b) :
    edgeDefect X (segment ℝ a b) ≤ 2 * facetExcess X a - degreeExcess X a := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {K : Face X // K.rank = 2 ∧ a ∈ (K : Set E)}
  obtain ⟨K, hK, hG⟩ := hab
  rw [hX.two_mul_facetExcess_sub_degreeExcess h4 ha, finsum_eq_sum_of_fintype]
  have hKa : a ∈ (K : Set E) := by
    rw [hG]
    exact left_mem_segment ℝ a b
  have hnn : ∀ K' : {K : Face X // K.rank = 2 ∧ a ∈ (K : Set E)},
      0 ≤ edgeDefect X (K'.val : Set E) := fun K' ↦ by
    obtain ⟨c, hc, d, -, -, hG'⟩ := (Face.rank_eq_two_iff hX K'.val).1 K'.property.1
    rw [hG']
    exact hX.edgeDefect_nonneg h4 hc ⟨K'.val, K'.property.1, hG'⟩
  have := Finset.single_le_sum (fun K' _ ↦ hnn K') (Finset.mem_univ (⟨K, hK, hKa⟩ :
    {K : Face X // K.rank = 2 ∧ a ∈ (K : Set E)}))
  rwa [hG] at this

/-! ### Step 1: one pyramid -/

/-- A `3`-polytope `K` with `k + 1` vertices, `k` of them in a face `G`, has at least `2k` edges:
the vertex `x` outside `G` has the `k` vertices of `G` as neighbours, and
every vertex has at least three neighbours. -/
private theorem two_mul_le_natCard_edges {K : Set E} (hK : PolytopeSet K)
    (h3 : finrank ℝ (vectorSpan ℝ K) = 3) (G : Face K) {x : E}
    (hx : extremePoints ℝ K \ (G : Set E) = {x}) {k : ℕ}
    (hGk : (extremePoints ℝ (G : Set E)).ncard = k)
    (hKk : (extremePoints ℝ K).ncard = k + 1) :
    2 * k ≤ Nat.card {L : Face K // L.rank = 2} := by
  classical
  have hxK : x ∈ extremePoints ℝ K := by
    have : x ∈ extremePoints ℝ K \ (G : Set E) := by rw [hx]; rfl
    exact this.1
  set Vf := hK.extremePoints_finite.toFinset with hVf
  have hxV : x ∈ Vf := hK.extremePoints_finite.mem_toFinset.2 hxK
  have hsum := hK.sum_natCard_edges_mem
  rw [← Finset.add_sum_erase _ _ hxV] at hsum
  have hdx : k ≤ Nat.card {L : Face K // L.rank = 2 ∧ x ∈ (L : Set E)} := by
    rw [hK.natCard_edges_mem_eq_ncard_isEdge hxK, ← hGk]
    exact ncard_le_ncard (fun b hb ↦ isEdge_of_diff_eq_singleton hK G hx hb)
      (hK.extremePoints_finite.subset fun u hu ↦ IsEdge.mem_extremePoints_right hu)
  have hrest := Finset.card_nsmul_le_sum (Vf.erase x)
    (fun v ↦ Nat.card {L : Face K // L.rank = 2 ∧ v ∈ (L : Set E)}) 3 fun v hv ↦ by
      rw [← h3]
      exact hK.finrank_le_natCard_edges_mem
        (hK.extremePoints_finite.mem_toFinset.1 (Finset.mem_of_mem_erase hv))
  have hcard : (Vf.erase x).card = k := by
    rw [Finset.card_erase_of_mem hxV, ← ncard_eq_toFinset_card _ hK.extremePoints_finite, hKk]
    rfl
  rw [hcard, smul_eq_mul] at hrest
  omega

/-- **Step 1** (one pyramid): a face `G` of rank `4` with `k + 1` vertices over a face `B ≤ G` of
rank `3` with `k` vertices has exactly one vertex `p` outside `B`; `p` is adjacent to every vertex
of `B`, every face of `X` inside `G` other than `G` and `B` has at most three vertices
(the apex edges lemma (b), (c) in the `3`-polytope `G`), and `G` has at least `2k` edges. -/
private theorem exists_apex (hX : PolytopeSet X) {k : ℕ} {G B : Face X} (hG : G.rank = 4)
    (hGk : (extremePoints ℝ (G : Set E)).ncard = k + 1) (hB : B.rank = 3)
    (hBk : (extremePoints ℝ (B : Set E)).ncard = k) (hBG : B ≤ G) :
    ∃ p, extremePoints ℝ (G : Set E) \ (B : Set E) = {p} ∧
      (∀ b ∈ extremePoints ℝ (B : Set E), IsEdge X p b) ∧
      (∀ L : Face X, (L : Set E) ⊆ G → (L : Set E) ≠ G → L ≠ B →
        (extremePoints ℝ (L : Set E)).ncard ≤ 3) ∧
      2 * k ≤ Nat.card {L : Face (G : Set E) // L.rank = 2} := by
  have hGP : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  have h3 : finrank ℝ (vectorSpan ℝ (G : Set E)) = 3 :=
    G.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hG
  have hBG' : (B : Set E) ⊆ G := SetLike.coe_subset_coe.2 hBG
  let B' : Face (G : Set E) := ⟨B, B.isFaceOf.of_subset G.isFaceOf hBG'⟩
  have hsub : extremePoints ℝ (B : Set E) ⊆ extremePoints ℝ (G : Set E) := fun v hv ↦
    mem_extremePoints_face.2 ⟨hBG' (mem_extremePoints_face.1 hv).1, (mem_extremePoints_face.1 hv).2⟩
  -- `V(G) \ B = V(G) \ V(B)` has one element
  have hdiff : extremePoints ℝ (G : Set E) \ (B : Set E) =
      extremePoints ℝ (G : Set E) \ extremePoints ℝ (B : Set E) := by
    ext v
    refine ⟨fun h ↦ ⟨h.1, fun hv ↦ h.2 (mem_extremePoints_face.1 hv).1⟩,
      fun h ↦ ⟨h.1, fun hv ↦ h.2 (mem_extremePoints_face.2 ⟨hv, ?_⟩)⟩⟩
    exact (mem_extremePoints_face.1 h.1).2
  have hone : (extremePoints ℝ (G : Set E) \ (B : Set E)).ncard = 1 := by
    rw [hdiff, ncard_sdiff hsub (hGP.extremePoints_finite.subset hsub), hGk, hBk]
    omega
  obtain ⟨p, hp⟩ := ncard_eq_one.1 hone
  have hpG : p ∈ (G : Set E) := by
    have : p ∈ extremePoints ℝ (G : Set E) \ (B : Set E) := by rw [hp]; rfl
    exact extremePoints_subset this.1
  refine ⟨p, hp, fun b hb ↦ ?_, fun L hLG hLG' hLB ↦ ?_, ?_⟩
  · exact (isEdge_face_iff G hpG (hBG' (extremePoints_subset hb))).1
      (isEdge_of_diff_eq_singleton hGP B' hp hb)
  · exact ncard_extremePoints_le_three_of_diff_eq_singleton hGP h3 (G := B') hB hp
      ⟨L, L.isFaceOf.of_subset G.isFaceOf hLG⟩ hLG' fun h ↦
        hLB (SetLike.coe_injective (congrArg (fun F : Face (G : Set E) ↦ (F : Set E)) h))
  · exact two_mul_le_natCard_edges hGP h3 B' hp hBk hGk

/-! ### Step 2: the common base -/

/-- **Step 2** (common base): two distinct faces `G ≠ G'` of rank `4` with `k + 1` vertices each,
in a polytope with `k + 3` vertices, share at least `k - 1 ≥ 4` vertices; so if every face inside
`G` other than `G` and `B` has at most three vertices, then `G ∩ G' = B`. -/
private theorem inter_eq_base (hX : PolytopeSet X) {k : ℕ} (hk : 5 ≤ k)
    (hn : (extremePoints ℝ X).ncard = k + 3) {G G' B : Face X} (hG : G.rank = 4)
    (hG' : G'.rank = 4) (hne : G ≠ G') (hGk : (extremePoints ℝ (G : Set E)).ncard = k + 1)
    (hG'k : (extremePoints ℝ (G' : Set E)).ncard = k + 1)
    (hL : ∀ L : Face X, (L : Set E) ⊆ G → (L : Set E) ≠ G → L ≠ B →
      (extremePoints ℝ (L : Set E)).ncard ≤ 3) :
    (G : Set E) ∩ G' = B := by
  have hVfin := hX.extremePoints_finite
  have hsubG : extremePoints ℝ (G : Set E) ⊆ extremePoints ℝ X := fun v hv ↦
    (mem_extremePoints_face.1 hv).2
  have hsubG' : extremePoints ℝ (G' : Set E) ⊆ extremePoints ℝ X := fun v hv ↦
    (mem_extremePoints_face.1 hv).2
  have hunion := ncard_le_ncard (union_subset hsubG hsubG') hVfin
  have hui := ncard_union_add_ncard_inter _ _ (hVfin.subset hsubG) (hVfin.subset hsubG')
  let L : Face X := ⟨(G : Set E) ∩ G', G.isFaceOf.inter G'.isFaceOf⟩
  have hLV : extremePoints ℝ (L : Set E) =
      extremePoints ℝ (G : Set E) ∩ extremePoints ℝ (G' : Set E) :=
    G.isFaceOf.extremePoints_inter G'.isFaceOf
  by_contra hLB
  have hLG : (L : Set E) ≠ G := fun h ↦ hne (eq_of_le_of_rank_eq hX
    (SetLike.coe_subset_coe.1 fun x hx ↦ (h.ge hx).2) (by rw [hG, hG']))
  have h3 := hL L inter_subset_left hLG fun h ↦ hLB (congrArg (fun F : Face X ↦ (F : Set E)) h)
  rw [hLV] at h3
  omega

/-! ### The lemma -/

/-- **Part (a), (b)**: let `X` be a polytope of dimension `4` with `k + 3`
vertices, `k ≥ 5`, and at most `3k + 5` edges, and let `G₁ ≠ G₂` be facets with `k + 1` vertices
containing faces `B₁ ≤ G₁`, `B₂ ≤ G₂` of rank `3` with `k` vertices. Then `X` has exactly
`3k + 5` edges, `B₁ = B₂ = G₁ ∩ G₂`, and the apex of `G₁` (its vertex outside `B₁`) is adjacent to
the apex of `G₂`. Steps 1-5: the apex edges, the common base, the count
from the two-exterior lemma (f) for `G₁`, the facet split at the apex `p` with the corner identity
against `δ_{pw} ≤ α_w ≤ 1`, and `deg w ≥ 4`. -/
theorem natCard_edges_eq_of_polygon_pyramids (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {k : ℕ} (hk : 5 ≤ k)
    (hn : (extremePoints ℝ X).ncard = k + 3)
    (h1 : Nat.card {K : Face X // K.rank = 2} ≤ 3 * k + 5) {G₁ G₂ B₁ B₂ : Face X}
    (hG₁ : G₁.rank = 4) (hG₂ : G₂.rank = 4) (hne : G₁ ≠ G₂)
    (hG₁k : (extremePoints ℝ (G₁ : Set E)).ncard = k + 1)
    (hG₂k : (extremePoints ℝ (G₂ : Set E)).ncard = k + 1) (hB₁ : B₁.rank = 3)
    (hB₂ : B₂.rank = 3) (hB₁k : (extremePoints ℝ (B₁ : Set E)).ncard = k)
    (hB₂k : (extremePoints ℝ (B₂ : Set E)).ncard = k) (hB₁G₁ : B₁ ≤ G₁) (hB₂G₂ : B₂ ≤ G₂) :
    Nat.card {K : Face X // K.rank = 2} = 3 * k + 5 ∧ B₁ = B₂ ∧ (G₁ : Set E) ∩ G₂ = B₁ ∧
      ∀ p ∈ extremePoints ℝ (G₁ : Set E), p ∉ (B₁ : Set E) →
        ∀ q ∈ extremePoints ℝ (G₂ : Set E), q ∉ (B₁ : Set E) → IsEdge X p q := by
  have hVfin := hX.extremePoints_finite
  have hne_edge : ∀ {a b : E}, IsEdge X a b → a ≠ b := fun h ↦ (isEdge_iff_isFaceOf_segment.1 h).1
  have hNfin : ∀ a : E, {u | IsEdge X a u}.Finite := fun a ↦
    hVfin.subset fun u hu ↦ IsEdge.mem_extremePoints_right hu
  -- Step 1: the two pyramids, with apices `p` and `q`
  obtain ⟨p, hp, hpB, hL₁, hf₁G⟩ := exists_apex hX hG₁ hG₁k hB₁ hB₁k hB₁G₁
  obtain ⟨q, hq, hqB, hL₂, -⟩ := exists_apex hX hG₂ hG₂k hB₂ hB₂k hB₂G₂
  -- Step 2: the common base
  have hI₁ := inter_eq_base hX hk hn hG₁ hG₂ hne hG₁k hG₂k hL₁
  have hI₂ := inter_eq_base hX hk hn hG₂ hG₁ hne.symm hG₂k hG₁k hL₂
  have hBB : B₁ = B₂ := SetLike.coe_injective (hI₁.symm.trans ((inter_comm _ _).trans hI₂))
  rw [← hBB] at hq hqB
  have hBG : (B₁ : Set E) ⊆ G₁ := SetLike.coe_subset_coe.2 hB₁G₁
  have hpm : p ∈ extremePoints ℝ (G₁ : Set E) \ (B₁ : Set E) := by rw [hp]; rfl
  have hqm : q ∈ extremePoints ℝ (G₂ : Set E) \ (B₁ : Set E) := by rw [hq]; rfl
  obtain ⟨hpG₁, hpV⟩ := mem_extremePoints_face.1 hpm.1
  obtain ⟨hqG₂, hqV⟩ := mem_extremePoints_face.1 hqm.1
  have hqG₁ : q ∉ (G₁ : Set E) := fun h ↦ hqm.2 (hI₁ ▸ ⟨h, hqG₂⟩)
  -- the vertices of `X` outside `G₁` are `q` and one more vertex `w`
  have hext2 : (extremePoints ℝ X \ (G₁ : Set E)).ncard = 2 := by
    have h : extremePoints ℝ X \ (G₁ : Set E) =
        extremePoints ℝ X \ extremePoints ℝ (G₁ : Set E) := by
      ext v
      exact ⟨fun h ↦ ⟨h.1, fun hv ↦ h.2 (mem_extremePoints_face.1 hv).1⟩,
        fun h ↦ ⟨h.1, fun hv ↦ h.2 (mem_extremePoints_face.2 ⟨hv, h.1⟩)⟩⟩
    have hsub : extremePoints ℝ (G₁ : Set E) ⊆ extremePoints ℝ X := fun v hv ↦
      (mem_extremePoints_face.1 hv).2
    rw [h, ncard_sdiff hsub (hVfin.subset hsub), hn, hG₁k]
    omega
  have hqext : q ∈ extremePoints ℝ X \ (G₁ : Set E) := ⟨hqV, hqG₁⟩
  have hone : ((extremePoints ℝ X \ (G₁ : Set E)) \ {q}).ncard = 1 := by
    rw [ncard_sdiff_singleton_of_mem hqext, hext2]
  obtain ⟨w, hw⟩ := ncard_eq_one.1 hone
  have hwm : w ∈ (extremePoints ℝ X \ (G₁ : Set E)) \ {q} := by rw [hw]; rfl
  obtain ⟨⟨hwV, hwG₁⟩, hwq⟩ := hwm
  have hqw : q ≠ w := fun h ↦ hwq h.symm
  have hext₁ : extremePoints ℝ X \ (G₁ : Set E) = {q, w} := by
    rw [← insert_eq_of_mem hqext, ← insert_sdiff_singleton, hw]
  have hwB : w ∉ extremePoints ℝ (B₁ : Set E) := fun h ↦
    hwG₁ (hBG (mem_extremePoints_face.1 h).1)
  -- every vertex of `X` is a vertex of the base, `p`, `q` or `w`
  have hcover : ∀ v ∈ extremePoints ℝ X,
      v ∈ extremePoints ℝ (B₁ : Set E) ∨ v = p ∨ v = q ∨ v = w := by
    intro v hv
    by_cases hvG : v ∈ (G₁ : Set E)
    · by_cases hvB : v ∈ (B₁ : Set E)
      · exact Or.inl (mem_extremePoints_face.2 ⟨hvB, hv⟩)
      · have h : v ∈ extremePoints ℝ (G₁ : Set E) \ (B₁ : Set E) :=
          ⟨mem_extremePoints_face.2 ⟨hvG, hv⟩, hvB⟩
        rw [hp] at h
        exact Or.inr (Or.inl h)
    · have h : v ∈ extremePoints ℝ X \ (G₁ : Set E) := ⟨hv, hvG⟩
      rw [hext₁] at h
      rcases h with h | h
      exacts [Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]
  -- Step 3: the count `f_1(X) = f_1(G₁) + (k + 1) + |U| + 1`
  have hcount := natCard_edges_two_exterior hX h4 hG₁ hqw hext₁
  rw [hG₁k] at hcount
  set U := {a ∈ extremePoints ℝ (G₁ : Set E) | IsEdge X q a ∧ IsEdge X w a} with hU
  have hUfin : U.Finite := hVfin.subset fun a ha ↦ (mem_extremePoints_face.1 ha.1).2
  have hdegw := hX.natCard_edges_mem_eq_ncard_isEdge hwV
  -- a neighbour of `w` in the base lies in `U`
  have hmemU : ∀ u, IsEdge X w u → u ∈ extremePoints ℝ (B₁ : Set E) → u ∈ U := fun u hu hub ↦
    ⟨mem_extremePoints_face.2 ⟨hBG (mem_extremePoints_face.1 hub).1,
      (mem_extremePoints_face.1 hub).2⟩, hqB u hub, hu⟩
  have hdeg2 : {u | IsEdge X w u}.ncard ≤ U.ncard + 2 := by
    have hsub : {u | IsEdge X w u} \ {p, q} ⊆ U := by
      rintro u ⟨hu, hupq⟩
      rcases hcover u (IsEdge.mem_extremePoints_right hu) with hub | h | h | h
      · exact hmemU u hu hub
      · exact absurd (Or.inl h) hupq
      · exact absurd (Or.inr h) hupq
      · exact absurd h.symm (hne_edge hu)
    have h := ncard_le_ncard_sdiff_add_ncard {u | IsEdge X w u} {p, q} (toFinite _)
    have h' := ncard_le_ncard hsub hUfin
    have h'' : ({p, q} : Set E).ncard ≤ 2 :=
      (ncard_insert_le _ _).trans (by rw [ncard_singleton])
    omega
  -- Step 4: `[p, q]` is an edge
  have hpq : IsEdge X p q := by
    by_contra hpq
    have hpw : IsEdge X p w :=
      (isEdge_exterior_of_mem hX h4 hG₁ hqw hext₁ hpm.1).resolve_left hpq
    -- the neighbours of `p` are the vertices of the base and `w`
    have hNp : ∀ u, IsEdge X p u → u ∈ extremePoints ℝ (B₁ : Set E) ∨ u = w := fun u hu ↦ by
      rcases hcover u (IsEdge.mem_extremePoints_right hu) with h | h | h | h
      · exact Or.inl h
      · exact absurd h.symm (hne_edge hu)
      · exact absurd (h ▸ hu) hpq
      · exact Or.inr h
    -- `α_p ≥ k - 3`
    have hαp : (k : ℤ) - 3 ≤ degreeExcess X p := by
      have hsub : insert w (extremePoints ℝ (B₁ : Set E)) ⊆ {u | IsEdge X p u} :=
        insert_subset hpw fun b hb ↦ hpB b hb
      have h := ncard_le_ncard hsub (hNfin p)
      rw [ncard_insert_of_notMem hwB (hVfin.subset fun v hv ↦ (mem_extremePoints_face.1 hv).2),
        hB₁k] at h
      rw [degreeExcess, hX.natCard_edges_mem_eq_ncard_isEdge hpV]
      omega
    -- every facet `H ≠ G₁` at `p` contains `[p, w]`
    have hsplit : {H : Face X | H.rank = 4 ∧ p ∈ (H : Set E)} =
        insert G₁ {H : Face X | H.rank = 4 ∧ segment ℝ p w ⊆ (H : Set E)} := by
      ext H
      refine ⟨fun ⟨hH4, hpH⟩ ↦ ?_, ?_⟩
      · by_cases hHG : H = G₁
        · exact Or.inl hHG
        refine Or.inr ⟨hH4, H.isFaceOf.convex.segment_subset hpH ?_⟩
        by_contra hwH
        have hHP : PolytopeSet (H : Set E) := H.isFaceOf.polytopeSet hX
        have hpH' : p ∈ extremePoints ℝ (H : Set E) := mem_extremePoints_face.2 ⟨hpH, hpV⟩
        -- `p` has at least three neighbours in `H`
        have h3 := hHP.finrank_le_natCard_edges_mem hpH'
        rw [H.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hH4,
          hHP.natCard_edges_mem_eq_ncard_isEdge hpH'] at h3
        -- the face `H ∩ G₁` of `G₁` has at most three vertices
        let L : Face X := ⟨(H : Set E) ∩ G₁, H.isFaceOf.inter G₁.isFaceOf⟩
        have hLV : extremePoints ℝ (L : Set E) =
            extremePoints ℝ (H : Set E) ∩ extremePoints ℝ (G₁ : Set E) :=
          H.isFaceOf.extremePoints_inter G₁.isFaceOf
        have hLG : (L : Set E) ≠ G₁ := fun h ↦ hHG (eq_of_le_of_rank_eq hX
          (SetLike.coe_subset_coe.1 fun x hx ↦ (h.ge hx).1) (by rw [hG₁, hH4])).symm
        have hLB : L ≠ B₁ := fun h ↦ hpm.2 (by
          rw [← h]
          exact ⟨hpH, hpG₁⟩)
        have hL3 := hL₁ L inter_subset_right hLG hLB
        have hpL : p ∈ extremePoints ℝ (L : Set E) := by
          rw [hLV]
          exact ⟨hpH', hpm.1⟩
        -- the neighbours of `p` in `H` are vertices of `H ∩ G₁` other than `p`
        have hsub : {u | IsEdge (H : Set E) p u} ⊆ extremePoints ℝ (L : Set E) \ {p} := by
          intro u hu
          have huH : u ∈ extremePoints ℝ (H : Set E) := IsEdge.mem_extremePoints_right hu
          have huX : IsEdge X p u := (isEdge_face_iff H hpH (extremePoints_subset huH)).1 hu
          refine ⟨?_, fun h ↦ hne_edge huX (mem_singleton_iff.1 h).symm⟩
          rw [hLV]
          refine ⟨huH, ?_⟩
          rcases hNp u huX with hub | rfl
          · exact mem_extremePoints_face.2 ⟨hBG (mem_extremePoints_face.1 hub).1,
              (mem_extremePoints_face.1 hub).2⟩
          · exact absurd (extremePoints_subset huH) hwH
        have hLfin : (extremePoints ℝ (L : Set E)).Finite :=
          hVfin.subset fun v hv ↦ (mem_extremePoints_face.1 hv).2
        have h := ncard_le_ncard hsub hLfin.sdiff
        rw [ncard_sdiff_singleton_of_mem hpL] at h
        omega
      · rintro (rfl | ⟨hH4, hseg⟩)
        · exact ⟨hG₁, hpG₁⟩
        · exact ⟨hH4, hseg (left_mem_segment ℝ p w)⟩
    -- so `β_p = δ_{pw}`
    have hβp : facetExcess X p = edgeDefect X (segment ℝ p w) := by
      have := hX.finite_face
      have hG₁not : G₁ ∉ {H : Face X | H.rank = 4 ∧ segment ℝ p w ⊆ (H : Set E)} := fun h ↦
        hwG₁ (h.2 (right_mem_segment ℝ p w))
      have hc := ncard_insert_of_notMem hG₁not (toFinite _)
      rw [← hsplit] at hc
      have e₁ : Nat.card {H : Face X // H.rank = 4 ∧ p ∈ (H : Set E)} =
          ({H : Face X | H.rank = 4 ∧ p ∈ (H : Set E)}).ncard :=
        Nat.card_coe_set_eq {H : Face X | H.rank = 4 ∧ p ∈ (H : Set E)}
      have e₂ : Nat.card {H : Face X // H.rank = 4 ∧ segment ℝ p w ⊆ (H : Set E)} =
          ({H : Face X | H.rank = 4 ∧ segment ℝ p w ⊆ (H : Set E)}).ncard :=
        Nat.card_coe_set_eq {H : Face X | H.rank = 4 ∧ segment ℝ p w ⊆ (H : Set E)}
      rw [facetExcess, edgeDefect, e₁, e₂, hc]
      push_cast
      ring
    -- the corner identity against `δ_{pw} ≤ α_w ≤ 1`
    have hcorner := edgeDefect_le_two_mul_facetExcess_sub hX h4 hpV hpw
    have hδw := hX.edgeDefect_le_degreeExcess h4 hwV hpw.symm
    rw [segment_symm] at hδw
    have hαw : degreeExcess X w ≤ 1 := by
      rw [degreeExcess, hdegw]
      omega
    have hk' : (5 : ℤ) ≤ k := by exact_mod_cast hk
    linarith
  -- Step 5: `deg w ≥ 4`
  have hdeg1 : {u | IsEdge X w u}.ncard ≤ U.ncard + 1 := by
    have hsub : {u | IsEdge X w u} \ {q} ⊆ U := by
      rintro u ⟨hu, huq⟩
      rcases hcover u (IsEdge.mem_extremePoints_right hu) with hub | h | h | h
      · exact hmemU u hu hub
      · exact ⟨h ▸ hpm.1, h ▸ hpq.symm, hu⟩
      · exact absurd h huq
      · exact absurd h.symm (hne_edge hu)
    have h := ncard_le_ncard_sdiff_add_ncard {u | IsEdge X w u} {q} (toFinite _)
    have h' := ncard_le_ncard hsub hUfin
    rw [ncard_singleton] at h
    omega
  have hw4 := hX.finrank_le_natCard_edges_mem hwV
  rw [h4, hdegw] at hw4
  refine ⟨by omega, hBB, hI₁, fun p' hp' hp'B q' hq' hq'B ↦ ?_⟩
  have hp'm : p' ∈ extremePoints ℝ (G₁ : Set E) \ (B₁ : Set E) := ⟨hp', hp'B⟩
  have hq'm : q' ∈ extremePoints ℝ (G₂ : Set E) \ (B₁ : Set E) := ⟨hq', hq'B⟩
  rw [hp] at hp'm
  rw [hq] at hq'm
  rw [mem_singleton_iff.1 hp'm, mem_singleton_iff.1 hq'm]
  exact hpq

end PolytopeSet

end KalaiD5
