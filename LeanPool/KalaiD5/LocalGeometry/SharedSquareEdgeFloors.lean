/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.Balinski
public import LeanPool.KalaiD5.LocalGeometry.Packing
public import LeanPool.KalaiD5.LocalGeometry.SharedSquareEdges
public import LeanPool.KalaiD5.LocalGeometry.SmallFacetEdges

/-!
# Shared square bases: the edge floors

Setting (SB) of the QQ price theorem: `X` is a polytope of dimension `4` with at most eight
vertices, `Q₁ ≠ Q₂` are square-pyramid facets (five vertices and five facets each) and `C` is a
square (rank `3`, four vertices) with `C ≤ Q₁`, `C ≤ Q₂`. Write `V(F)` for
`extremePoints ℝ (F : Set E)`, `f₁(F)` for the number of faces of rank `2` of `F` and `deg_F w` for
the number of those containing `w`; `e`, `u`, `g`, `z` are `facetSurplus`, `charge`, `toricG2`,
`flagDefect`.
* (b) `PolytopeSet.twenty_le_natCard_edges_of_shared_base_of_six`: let `R` be a facet with six
  vertices and suppose `f₁(X) ≤ 19`. Steps 1-3 (`exists_labelling_of_shared_base_of_six`)
  give `f₀(X) = 8`, `f₁(X) = 19`, `f₁(R) = 10`, `V(X) \ R = {x, y}`, distinct vertices
  `p, q, a, b` of `R` with the five edges `[p, q]`, `[p, a]`, `[q, a]`, `[p, b]`, `[q, b]`,
  `U = {a, b}` and `[a, b]` not an edge.
  Step 4: a remote facet of `R` would select an edge with both ends in `U` (the two exterior lemma
  (d), `exists_selectedEdge_of_remote`), so there is none and the two exterior lemma (f)
  (`facetSurplus_sub_charge_two_exterior`) gives `e = 2` at `u = 3`. Packing (the packing theorem
  (e), `disjointFacetPairs_add_le_charge`) gives `g ≤ 0`, so `g = 0` (`toricG2_nonneg`), and
  `z = g = 0` by the local identities lemma (c) (`toricG2_eq_of_finrank_eq_four`).
  Step 5 (`natCard_edges_mem_eq_of_flagDefect_eq_zero`): at `z = 0` every edge defect vanishes
  (`finsum_edgeDefect`, `edgeDefect_nonneg`), so the corner identity
  (`two_mul_facetExcess_sub_degreeExcess`) gives `deg w = 2 β_w + 4`.
  Step 6: `deg_R a = deg a - 2` (`natCard_edges_mem_eq_add_two`) is even and at least three, so at
  least four; likewise at `b`. The degrees in `R` sum to `20` (`sum_natCard_edges_mem`), so `p` and
  `q` have degree three in `R` (`natCard_edges_mem_le_three`), with neighbours exactly
  `{q, a, b}` and `{p, a, b}` (`eq_or_eq_or_eq_of_isEdge`).
  Step 7: Balinski's theorem (`reflTransGen_isEdge_of_card_lt`) joins `p` to a sixth vertex
  `c` of `R` by a path avoiding `a` and `b`; every step from `{p, q}` stays in `{p, q}`.
* (c) `PolytopeSet.seventeen_le_natCard_edges_of_shared_base`: at `f₀(X) = 7` no facet has six
  vertices (`ncard_extremePoints_eq_eight_of_shared_base`), so by (a) every facet has at most
  five, and the small facet edges lemma (b) (`vertexSurplus_add_one_le_charge_of_le_nine`) gives
  `f₁ ≥ 3 · 7 - 4`. `PolytopeSet.twenty_le_natCard_edges_of_shared_base`: at `f₀(X) = 8`, (b) if
  some facet has six vertices, and otherwise (a) and the small facet edges lemma (b), `f₁ ≥ 3 · 8 -
  4`.
* (d) `PolytopeSet.ncard_extremePoints_facet_le_five_of_shared_base`: by (a) and (b).
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-! ### Helpers -/

/-- A vertex of a face `G` of `X` is a vertex of `X` lying in `G`. -/
private theorem mem_extremePoints_face {G : Face X} {w : E} :
    w ∈ extremePoints ℝ (G : Set E) ↔ w ∈ (G : Set E) ∧ w ∈ extremePoints ℝ X := by
  have h : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ X :=
    G.isFaceOf.extremePoints_eq
  rw [h]
  rfl

/-- **Step 5** of the QQ edge floors corollary (b): if `z = 0`, every vertex `w` of a four-polytope
has `deg w = 2 β_w + 4`. All edge defects vanish (`finsum_edgeDefect`, `edgeDefect_nonneg`), and the
corner identity `2 β_w - α_w = ∑_{K ∋ w} δ_K` (`two_mul_facetExcess_sub_degreeExcess`) gives
`α_w = 2 β_w`. -/
private theorem natCard_edges_mem_eq_of_flagDefect_eq_zero (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hz : flagDefect X = 0) {w : E}
    (hw : w ∈ extremePoints ℝ X) :
    (Nat.card {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)} : ℤ) = 2 * facetExcess X w + 4 := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {K : Face X // K.rank = 2}
  have hnn : ∀ K : {K : Face X // K.rank = 2}, 0 ≤ edgeDefect X (K.val : Set E) := fun K ↦ by
    obtain ⟨v, hv, v', -, -, hK⟩ := (Face.rank_eq_two_iff hX K.val).1 K.property
    rw [hK]
    exact hX.edgeDefect_nonneg h4 hv ⟨K.val, K.property, hK⟩
  have hsum := hX.finsum_edgeDefect h4
  rw [hz, finsum_eq_sum_of_fintype] at hsum
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun K _ ↦ hnn K).1 hsum
  have hK0 : ∑ᶠ K : {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)},
      edgeDefect X (K.val : Set E) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun K ↦ h0 ⟨K.val, K.property.1⟩ (Finset.mem_univ _)
  have hc := hX.two_mul_facetExcess_sub_degreeExcess h4 hw
  rw [hK0, degreeExcess] at hc
  linarith

/-- **Step 6** of the QQ edge floors corollary (b): if `V(X) \ R = {x, y}` and the vertex `a` of
`R` is
adjacent to `x` and to `y`, then `deg a = deg_R a + 2`. An edge of `X` at `a` ends in `R`, where it
is an edge of `R` (F1, `isEdge_face_iff`), or at `x` or `y`. -/
private theorem natCard_edges_mem_eq_add_two (hX : PolytopeSet X) {R : Face X} {x y : E}
    (hxy : x ≠ y) (hext : extremePoints ℝ X \ (R : Set E) = {x, y}) {a : E}
    (ha : a ∈ extremePoints ℝ (R : Set E)) (hxa : IsEdge X x a) (hya : IsEdge X y a) :
    Nat.card {K : Face X // K.rank = 2 ∧ a ∈ (K : Set E)} =
      Nat.card {K : Face (R : Set E) // K.rank = 2 ∧ a ∈ (K : Set E)} + 2 := by
  have hRp : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  obtain ⟨haR, haX⟩ := mem_extremePoints_face.1 ha
  rw [hX.natCard_edges_mem_eq_ncard_isEdge haX, hRp.natCard_edges_mem_eq_ncard_isEdge ha]
  have hx : x ∈ extremePoints ℝ X \ (R : Set E) := by rw [hext]; exact mem_insert x {y}
  have hy : y ∈ extremePoints ℝ X \ (R : Set E) := by rw [hext]; exact mem_insert_of_mem x rfl
  have hmem : ∀ {w : E}, IsEdge (R : Set E) a w → w ∈ (R : Set E) := fun h ↦
    extremePoints_subset h.mem_extremePoints_right
  have hsplit : {w | IsEdge X a w} = {w | IsEdge (R : Set E) a w} ∪ {x, y} := by
    ext w
    refine ⟨fun h ↦ ?_, ?_⟩
    · by_cases hwR : w ∈ (R : Set E)
      · exact Or.inl ((isEdge_face_iff R haR hwR).2 h)
      · have hw : w ∈ extremePoints ℝ X \ (R : Set E) := ⟨h.mem_extremePoints_right, hwR⟩
        rw [hext] at hw
        exact Or.inr hw
    · rintro (h | rfl | rfl)
      · exact (isEdge_face_iff R haR (hmem h)).1 h
      · exact hxa.symm
      · exact hya.symm
  have hdisj : Disjoint {w | IsEdge (R : Set E) a w} {x, y} := by
    rw [Set.disjoint_left]
    rintro w h (rfl | rfl)
    exacts [hx.2 (hmem h), hy.2 (hmem h)]
  have hfin : {w | IsEdge (R : Set E) a w}.Finite :=
    hRp.extremePoints_finite.subset fun _ h ↦ h.mem_extremePoints_right
  rw [hsplit, ncard_union_eq hdisj hfin (toFinite _), ncard_pair hxy]

/-- **Step 6** of the QQ edge floors corollary (b), the degree count: in a polytope `R` of
dimension `3`
with six vertices and ten edges, if the distinct vertices `a`, `b` have degree at least four, every
other vertex `p` has degree at most three. The degrees sum to `20` (`sum_natCard_edges_mem`), and
the three vertices other than `p, a, b` have degree at least three (`finrank_le_natCard_edges_mem`,
the cnt vertex degree lemma). -/
private theorem natCard_edges_mem_le_three {R : Set E} (hR : PolytopeSet R)
    (h3 : finrank ℝ (vectorSpan ℝ R) = 3) (h6 : (extremePoints ℝ R).ncard = 6)
    (h10 : Nat.card {K : Face R // K.rank = 2} = 10) {p a b : E}
    (hp : p ∈ extremePoints ℝ R) (ha : a ∈ extremePoints ℝ R) (hb : b ∈ extremePoints ℝ R)
    (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b)
    (ha4 : 4 ≤ Nat.card {K : Face R // K.rank = 2 ∧ a ∈ (K : Set E)})
    (hb4 : 4 ≤ Nat.card {K : Face R // K.rank = 2 ∧ b ∈ (K : Set E)}) :
    Nat.card {K : Face R // K.rank = 2 ∧ p ∈ (K : Set E)} ≤ 3 := by
  classical
  have hsum := hR.sum_natCard_edges_mem
  rw [h10] at hsum
  set T := hR.extremePoints_finite.toFinset with hT
  have hS : ({p, a, b} : Finset E) ⊆ T := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rw [hT, Finite.mem_toFinset]
    rcases hv with rfl | rfl | rfl
    exacts [hp, ha, hb]
  have hT6 : T.card = 6 := by rw [← h6, ncard_eq_toFinset_card _ hR.extremePoints_finite]
  have hS3 : ({p, a, b} : Finset E).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hpa, hpb]), Finset.card_pair hab]
  have hrest : (T \ {p, a, b}).card • 3 ≤
      ∑ v ∈ T \ {p, a, b}, Nat.card {K : Face R // K.rank = 2 ∧ v ∈ (K : Set E)} :=
    Finset.card_nsmul_le_sum _ _ _ fun v hv ↦ by
      have h := hR.finrank_le_natCard_edges_mem
        (hR.extremePoints_finite.mem_toFinset.1 (Finset.mem_sdiff.1 hv).1)
      rwa [h3] at h
  rw [Finset.card_sdiff_of_subset hS, hT6, hS3, smul_eq_mul] at hrest
  have hsplit := Finset.sum_sdiff hS
    (f := fun v ↦ Nat.card {K : Face R // K.rank = 2 ∧ v ∈ (K : Set E)})
  rw [Finset.sum_insert (by simp [hpa, hpb]), Finset.sum_pair hab, hsum] at hsplit
  omega

/-- **Step 6** of the QQ edge floors corollary (b), the neighbours: a vertex `v` of degree at most
three with three distinct neighbours `v'`, `a`, `b` has no other neighbour
(`natCard_edges_mem_eq_ncard_isEdge`). -/
private theorem eq_or_eq_or_eq_of_isEdge {R : Set E} (hR : PolytopeSet R) {v v' a b : E}
    (hv : v ∈ extremePoints ℝ R)
    (h3 : Nat.card {K : Face R // K.rank = 2 ∧ v ∈ (K : Set E)} ≤ 3) (hv'a : v' ≠ a)
    (hv'b : v' ≠ b) (hab : a ≠ b) (ev' : IsEdge R v v') (ea : IsEdge R v a) (eb : IsEdge R v b) :
    ∀ w, IsEdge R v w → w = v' ∨ w = a ∨ w = b := by
  intro w hw
  rw [hR.natCard_edges_mem_eq_ncard_isEdge hv] at h3
  have hsub : ({v', a, b} : Set E) ⊆ {w | IsEdge R v w} :=
    insert_subset ev' (insert_subset ea (singleton_subset_iff.2 eb))
  have hfin : {w | IsEdge R v w}.Finite :=
    hR.extremePoints_finite.subset fun _ h ↦ h.mem_extremePoints_right
  have heq := eq_of_subset_of_ncard_le hsub
    (by rw [ncard_insert_of_notMem (by simp [hv'a, hv'b]), ncard_pair hab]; exact h3) hfin
  have hw' : w ∈ {w | IsEdge R v w} := hw
  rw [← heq] at hw'
  exact hw'

/-! ### (b): a facet with six vertices -/

/-- **Part (b)**: under the hypotheses (SB) of
`ncard_extremePoints_eq_eight_of_shared_base`, if some facet `R` has six vertices, then
`f₁(X) ≥ 20`. Assuming `f₁(X) ≤ 19`, Steps 1-3 (`exists_labelling_of_shared_base_of_six`) label
the vertices; there is no remote facet of `R`, so `e = 2`, and packing gives `g = z = 0`; then all
degrees are even, `p` and `q` have no neighbour in `R` outside `{p, q, a, b}`, and Balinski's
theorem in `R` fails for the cut `{a, b}`. -/
theorem twenty_le_natCard_edges_of_shared_base_of_six (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h8 : (extremePoints ℝ X).ncard ≤ 8)
    {Q₁ Q₂ C : Face X} (hQ₁ : Q₁.rank = 4) (hQ₂ : Q₂.rank = 4) (hne : Q₁ ≠ Q₂)
    (hS₁ : (extremePoints ℝ (Q₁ : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q₁ : Set E) // K.rank = 3} = 5)
    (hS₂ : (extremePoints ℝ (Q₂ : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q₂ : Set E) // K.rank = 3} = 5)
    (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hC₁ : C ≤ Q₁)
    (hC₂ : C ≤ Q₂) (R : Face X) (hR : R.rank = 4)
    (hR6 : (extremePoints ℝ (R : Set E)).ncard = 6) :
    20 ≤ Nat.card {K : Face X // K.rank = 2} := by
  classical
  by_contra! h19
  obtain ⟨h8', hf19, hR10, x, y, p, q, a, b, hxy, hext, hp, hq, ha, hb, hpq, hpa, hpb, hqa, hqb,
    hab, epq, epa, eqa, epb, eqb, hU, nab⟩ :=
    exists_labelling_of_shared_base_of_six hX h4 h8 hQ₁ hQ₂ hne hS₁ hS₂ hC hC4 hC₁ hC₂ R hR hR6
      (by omega)
  -- Step 4: no remote facet, so `e = 2`; packing gives `g = 0` and then `z = 0`
  have ht : Nat.card {G : Face X // G.rank = 4 ∧ G ≠ R ∧
      ∀ C : Face X, C.rank = 3 → C ≤ R → ¬ C ≤ G} = 0 := by
    refine Nat.card_eq_zero.2 (Or.inl ⟨fun ⟨G, hG, hGR, hrem⟩ ↦ ?_⟩)
    obtain ⟨a', b', hab', ha', hb', e', -⟩ :=
      exists_selectedEdge_of_remote hX h4 hR hxy hext hG hGR hrem
    rw [hU] at ha' hb'
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    exacts [hab' rfl, nab e', nab e'.symm, hab' rfl]
  have he := facetSurplus_sub_charge_two_exterior hX h4 hR hxy hext
  rw [ht, hU, ncard_pair hab] at he
  have hu : charge X = 3 := by
    rw [charge, hf19, h8']
    norm_num
  have he2 : facetSurplus X = 2 := by
    push_cast at he
    linarith
  have hpack := hX.disjointFacetPairs_add_le_charge h4
  rw [he2, hu] at hpack
  have hD : (0 : ℤ) ≤ disjointFacetPairs X := Nat.cast_nonneg _
  have hg0 := hX.toricG2_nonneg (by omega : 3 ≤ finrank ℝ (vectorSpan ℝ X))
  have hg := hX.toricG2_eq_of_finrank_eq_four h4
  rw [he2, hu, vertexSurplus, h8'] at hg
  have hz : flagDefect X = 0 := by
    push_cast at hg
    linarith
  -- Steps 5-6: `a` and `b` have degree at least four in `R`, so `p` and `q` have degree three
  have hRp : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  have hR3 : finrank ℝ (vectorSpan ℝ (R : Set E)) = 3 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one R hR
  have hdeg4 : ∀ {w : E},
      w ∈ {w ∈ extremePoints ℝ (R : Set E) | IsEdge X x w ∧ IsEdge X y w} →
        4 ≤ Nat.card {K : Face (R : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} := by
    rintro w ⟨hw, hxw, hyw⟩
    have h1 := natCard_edges_mem_eq_add_two hX hxy hext hw hxw hyw
    have h2 := natCard_edges_mem_eq_of_flagDefect_eq_zero hX h4 hz (mem_extremePoints_face.1 hw).2
    have h3 := hRp.finrank_le_natCard_edges_mem hw
    rw [hR3] at h3
    omega
  have ha4 := hdeg4 (by rw [hU]; exact mem_insert a {b})
  have hb4 := hdeg4 (by rw [hU]; exact mem_insert_of_mem a rfl)
  have hE : ∀ {v w : E}, v ∈ extremePoints ℝ (R : Set E) → w ∈ extremePoints ℝ (R : Set E) →
      IsEdge X v w → IsEdge (R : Set E) v w := fun hv hw h ↦
    (isEdge_face_iff R (extremePoints_subset hv) (extremePoints_subset hw)).2 h
  have hpN := eq_or_eq_or_eq_of_isEdge hRp hp
    (natCard_edges_mem_le_three hRp hR3 hR6 hR10 hp ha hb hpa hpb hab ha4 hb4) hqa hqb hab
    (hE hp hq epq) (hE hp ha epa) (hE hp hb epb)
  have hqN := eq_or_eq_or_eq_of_isEdge hRp hq
    (natCard_edges_mem_le_three hRp hR3 hR6 hR10 hq ha hb hqa hqb hab ha4 hb4) hpa hpb hab
    (hE hq hp epq.symm) (hE hq ha eqa) (hE hq hb eqb)
  -- Step 7: a sixth vertex `c` of `R`, and Balinski's theorem for the cut `{a, b}`
  obtain ⟨c, hc, hcW⟩ := exists_mem_notMem_of_ncard_lt_ncard
    (s := ({p, q, a, b} : Set E)) (t := extremePoints ℝ (R : Set E))
    (by
      rw [hR6]
      refine (ncard_insert_le _ _).trans_lt ?_
      have := (ncard_insert_le q ({a, b} : Set E)).trans (by rw [ncard_pair hab])
      omega)
    (toFinite _)
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hcW
  have hpath := reflTransGen_isEdge_of_card_lt hRp {a, b}
    (by rw [hR3]; exact Finset.card_le_two.trans_lt (by norm_num)) hp hc
    (by simp [hpa, hpb]) (by simp [hcW.2.2.1, hcW.2.2.2])
  have hreach : ∀ z, Relation.ReflTransGen (fun u v ↦ IsEdge (R : Set E) u v ∧
      u ∉ ({a, b} : Finset E) ∧ v ∉ ({a, b} : Finset E)) p z → z = p ∨ z = q := by
    intro z hz
    induction hz with
    | refl => exact Or.inl rfl
    | tail _ hstep ih =>
      obtain ⟨e, -, hw⟩ := hstep
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      rcases ih with h | h
      · rcases hpN _ (h ▸ e) with h' | h' | h'
        exacts [Or.inr h', absurd h' hw.1, absurd h' hw.2]
      · rcases hqN _ (h ▸ e) with h' | h' | h'
        exacts [Or.inl h', absurd h' hw.1, absurd h' hw.2]
  rcases hreach c hpath with h | h
  exacts [hcW.1 h, hcW.2.1 h]

/-! ### (c): the edge floors at seven and eight vertices -/

/-- **Part (c)**, seven vertices: under the hypotheses (SB) of
`ncard_extremePoints_eq_eight_of_shared_base`, if `f₀(X) = 7`, then `f₁(X) ≥ 17`. No facet has six
vertices (a six-vertex facet forces `f₀(X) = 8`), so by (a) every facet has at most five, and
the small facet edges lemma (b) gives `f₁ ≥ 3 · 7 - 4`. -/
theorem seventeen_le_natCard_edges_of_shared_base (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h8 : (extremePoints ℝ X).ncard ≤ 8)
    {Q₁ Q₂ C : Face X} (hQ₁ : Q₁.rank = 4) (hQ₂ : Q₂.rank = 4) (hne : Q₁ ≠ Q₂)
    (hS₁ : (extremePoints ℝ (Q₁ : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q₁ : Set E) // K.rank = 3} = 5)
    (hS₂ : (extremePoints ℝ (Q₂ : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q₂ : Set E) // K.rank = 3} = 5)
    (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hC₁ : C ≤ Q₁)
    (hC₂ : C ≤ Q₂) (h7 : (extremePoints ℝ X).ncard = 7) :
    17 ≤ Nat.card {K : Face X // K.rank = 2} := by
  have hcap : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard ≤ 5 := fun G hG ↦ by
    have h6 := ncard_extremePoints_facet_le_six_of_shared_base hX h4 h8 hQ₁ hQ₂ hne hS₁ hS₂ hC
      hC4 hC₁ hC₂ G hG
    by_contra! h5
    have h8' := (ncard_extremePoints_eq_eight_of_shared_base hX h4 h8 hQ₁ hQ₂ hne hS₁ hS₂ hC hC4
      hC₁ hC₂ G hG (by omega)).1
    omega
  have h := vertexSurplus_add_one_le_charge_of_le_nine hX h4 hcap (by omega) (by omega)
  rw [vertexSurplus, charge, h7] at h
  push_cast at h
  omega

/-- **Part (c)**, eight vertices: under the hypotheses (SB) of
`ncard_extremePoints_eq_eight_of_shared_base`, if `f₀(X) = 8`, then `f₁(X) ≥ 20`. By (b) if some
facet has six vertices; otherwise, by (a), every facet has at most five, and
the small facet edges lemma (b) gives `f₁ ≥ 3 · 8 - 4`. -/
theorem twenty_le_natCard_edges_of_shared_base (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h8 : (extremePoints ℝ X).ncard ≤ 8)
    {Q₁ Q₂ C : Face X} (hQ₁ : Q₁.rank = 4) (hQ₂ : Q₂.rank = 4) (hne : Q₁ ≠ Q₂)
    (hS₁ : (extremePoints ℝ (Q₁ : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q₁ : Set E) // K.rank = 3} = 5)
    (hS₂ : (extremePoints ℝ (Q₂ : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q₂ : Set E) // K.rank = 3} = 5)
    (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hC₁ : C ≤ Q₁)
    (hC₂ : C ≤ Q₂) (hn8 : (extremePoints ℝ X).ncard = 8) :
    20 ≤ Nat.card {K : Face X // K.rank = 2} := by
  by_cases h6 : ∃ R : Face X, R.rank = 4 ∧ (extremePoints ℝ (R : Set E)).ncard = 6
  · obtain ⟨R, hR, hR6⟩ := h6
    exact twenty_le_natCard_edges_of_shared_base_of_six hX h4 h8 hQ₁ hQ₂ hne hS₁ hS₂ hC hC4 hC₁
      hC₂ R hR hR6
  push Not at h6
  have hcap : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard ≤ 5 := fun G hG ↦ by
    have := ncard_extremePoints_facet_le_six_of_shared_base hX h4 h8 hQ₁ hQ₂ hne hS₁ hS₂ hC hC4
      hC₁ hC₂ G hG
    have := h6 G hG
    omega
  have h := vertexSurplus_add_one_le_charge_of_le_nine hX h4 hcap (by omega) (by omega)
  rw [vertexSurplus, charge, hn8] at h
  push_cast at h
  omega

/-! ### (d): at most five vertices per facet below twenty edges -/

/-- **Part (d)**: under the hypotheses (SB) of
`ncard_extremePoints_eq_eight_of_shared_base`, if `f₁(X) ≤ 19`, every facet of `X` has at most five
vertices: at most six by (a), and not six by (b). -/
theorem ncard_extremePoints_facet_le_five_of_shared_base (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h8 : (extremePoints ℝ X).ncard ≤ 8)
    {Q₁ Q₂ C : Face X} (hQ₁ : Q₁.rank = 4) (hQ₂ : Q₂.rank = 4) (hne : Q₁ ≠ Q₂)
    (hS₁ : (extremePoints ℝ (Q₁ : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q₁ : Set E) // K.rank = 3} = 5)
    (hS₂ : (extremePoints ℝ (Q₂ : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q₂ : Set E) // K.rank = 3} = 5)
    (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hC₁ : C ≤ Q₁)
    (hC₂ : C ≤ Q₂) (h19 : Nat.card {K : Face X // K.rank = 2} ≤ 19) (G : Face X)
    (hG : G.rank = 4) : (extremePoints ℝ (G : Set E)).ncard ≤ 5 := by
  have h6 := ncard_extremePoints_facet_le_six_of_shared_base hX h4 h8 hQ₁ hQ₂ hne hS₁ hS₂ hC hC4
    hC₁ hC₂ G hG
  by_contra! h5
  have := twenty_le_natCard_edges_of_shared_base_of_six hX h4 h8 hQ₁ hQ₂ hne hS₁ hS₂ hC hC4 hC₁
    hC₂ G hG (by omega)
  omega

end PolytopeSet

end KalaiD5
