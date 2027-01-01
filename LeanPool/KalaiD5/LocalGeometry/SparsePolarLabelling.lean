/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.LabelledFacetPairs
public import LeanPool.KalaiD5.LocalGeometry.SparsePolarPath

/-!
# The labelling and the facets through `p` and `q` of a sparse four-polytope

Let `X` be a polytope of dimension `4` with seven vertices and eighteen edges satisfying (TZ), with
`ζ ∈ {2, 3}` facets of kind Z. `exists_sparseFacets_labelling_pq`: the vertices can be labelled
`σ = (a, p, q, b, c₁, c₂, c₃)`, written `0, …, 6`, so that the nonedges are `{a, p}, {p, q}, {q, b}`
and, for one of the three facet lists `sparseFacets k` (`LabelledFacetPairs.lean`), the facets
through `p` or `q` are exactly the listed sets containing `1` or `2`; every facet of kind Z is
among them.

Route. Start from the nonedge path (`exists_path_nonEdges_of_seven_eighteen`), with `C` numbered
arbitrarily, and read a facet `G` through its label set `ℓ(G) = {i | σ i ∈ G}`.
* `labelAdm_faceLabels`: `ℓ(G)` has four labels and no nonedge pair (a tetrahedron), or five
  labels and exactly one nonedge pair (`exists_apexPair_of_bipyramid`).
* `labelCompat_faceLabels`: for distinct facets `R, G`, `|ℓ(R) ∩ ℓ(G)| ≤ 3`
  (`ncard_extremePoints_inter_le_three_of_facets`), and if `R` has kind Z, `ℓ(G)` does not contain
  the equator of `R` (`eq_of_le_of_forall_mem_of_bipyramid` applied to the face `R ∩ G`).
* `exists_facet_faceLabels_inter`: `p` and `q` have degree four, and every three-element set `T` of
  neighbours of `v ∈ {p, q}` is `N(v) ∩ V(G)` for a facet `G ∋ v`
  (`existsUnique_facet_inter_neighbours_eq`). So the facets through `p` are four facets
  `G_p(C), G_p(bC₁), G_p(bC₂), G_p(bC₃)`, each with at most three candidate label sets, and
  likewise at `q`; two facets through `p` with the same `T` share four vertices, so are equal.
* `labelling_cases`: the finite case analysis, by `decide +kernel` over the `24 · 24` candidate
  configurations. If the eight label sets are pairwise compatible and two of them have five labels
  (`ζ ≥ 2`), then, after a relabelling that preserves the nonedges (the exchange
  `(a, p) ↔ (b, q)` and a renumbering of `C`), they are the members of `sparseFacets k` containing
  `1` or `2`. This is the argument of (c) and the case selection of (d): `apC` and `qbC` are
  excluded by the equator argument, `M = pqC` is a facet through `p` iff it is one through `q`, and
  at most one `apbCᵢ` and one `qbaCⱼ` occur, with `i ≠ j`.
-/

@[expose] public section

open Set Module

namespace KalaiD5.PolytopeSet

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### The finite part -/

/-- The nonedge label pairs `{a, p}, {p, q}, {q, b}`. -/
private abbrev nonEdgeLabels : Finset (Finset (Fin 7)) := {{0, 1}, {1, 2}, {2, 3}}

/-- The possible label sets of a facet: four labels without a nonedge pair (kind T), or five labels
with exactly one nonedge pair (kind Z). -/
private def LabelAdm (s : Finset (Fin 7)) : Prop :=
  (s.card = 4 ∧ ∀ i ∈ s, ∀ j ∈ s, {i, j} ∉ nonEdgeLabels) ∨
    (s.card = 5 ∧ ∃ i ∈ s, ∃ j ∈ s, {i, j} ∈ nonEdgeLabels ∧
      ∀ i' ∈ s, ∀ j' ∈ s, {i', j'} ∈ nonEdgeLabels → ({i', j'} : Finset (Fin 7)) = {i, j})

private instance : DecidablePred LabelAdm := fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- The second label set does not contain the equator off a nonedge in the first. -/
private def LabelEquatorClear (s t : Finset (Fin 7)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, {i, j} ∈ nonEdgeLabels → ¬ s \ {i, j} ⊆ t

private instance (s t : Finset (Fin 7)) (i j : Fin 7) :
    Decidable (s \ {i, j} ⊆ t) := inferInstanceAs (Decidable (s \ {i, j} ⊆ t))

private instance (s t : Finset (Fin 7)) : Decidable (LabelEquatorClear s t) := by
  unfold LabelEquatorClear
  infer_instance

/-- The label sets of two distinct facets share at most three labels. A first set of five labels
also imposes the equator condition. -/
private def LabelCompat (s t : Finset (Fin 7)) : Prop :=
  (s ∩ t).card ≤ 3 ∧ (s.card = 5 → LabelEquatorClear s t)

private instance (s t : Finset (Fin 7)) : Decidable (LabelCompat s t) := by
  unfold LabelCompat
  infer_instance

/-- The labels `p = 1` and `q = 2` of the two vertices of degree four. -/
private abbrev apexLabel : Fin 2 → Fin 7 := ![1, 2]

/-- The neighbours `b, c₁, c₂, c₃` of `p` and `a, c₁, c₂, c₃` of `q`. -/
private abbrev nbr : Fin 2 → Finset (Fin 7) := ![{3, 4, 5, 6}, {0, 4, 5, 6}]

/-- The three-element sets of neighbours: `C, bC₁, bC₂, bC₃` at `p`, `C, aC₁, aC₂, aC₃` at `q`. -/
private abbrev nbrSets : Fin 2 → Fin 4 → Finset (Fin 7) :=
  ![![{4, 5, 6}, {3, 5, 6}, {3, 4, 6}, {3, 4, 5}], ![{4, 5, 6}, {0, 5, 6}, {0, 4, 6}, {0, 4, 5}]]

/-- The candidate label sets of the facet `G_v(nbrSets v m)`: `pC, pqC, apC` and `pbCₘ, apbCₘ` at
`p`; `qC, pqC, qbC` and `qaCₘ, qbaCₘ` at `q`. -/
private abbrev cands : Fin 2 → Fin 4 → Finset (Finset (Fin 7)) :=
  ![![{{1, 4, 5, 6}, {1, 2, 4, 5, 6}, {0, 1, 4, 5, 6}}, {{1, 3, 5, 6}, {0, 1, 3, 5, 6}},
      {{1, 3, 4, 6}, {0, 1, 3, 4, 6}}, {{1, 3, 4, 5}, {0, 1, 3, 4, 5}}],
    ![{{2, 4, 5, 6}, {1, 2, 4, 5, 6}, {2, 3, 4, 5, 6}}, {{0, 2, 5, 6}, {0, 2, 3, 5, 6}},
      {{0, 2, 4, 6}, {0, 2, 3, 4, 6}}, {{0, 2, 4, 5}, {0, 2, 3, 4, 5}}]]

open Equiv in
/-- The relabellings preserving the nonedges: the permutations of `c₁, c₂, c₃`, possibly composed
with the exchange `(a, p, q, b) ↦ (b, q, p, a)`. -/
private abbrev syms : List (Perm (Fin 7)) :=
  [1, swap 4 5, swap 4 6, swap 5 6, swap 4 5 * swap 4 6, swap 4 6 * swap 4 5,
    swap 0 3 * swap 1 2, swap 0 3 * swap 1 2 * swap 4 5, swap 0 3 * swap 1 2 * swap 4 6,
    swap 0 3 * swap 1 2 * swap 5 6, swap 0 3 * swap 1 2 * (swap 4 5 * swap 4 6),
    swap 0 3 * swap 1 2 * (swap 4 6 * swap 4 5)]

/-- The hypotheses of the case analysis on the label sets `F` of the facets through `p` or `q`. -/
private def CasesHyp (F : Finset (Finset (Fin 7))) : Prop :=
  (∀ x ∈ F, ∀ y ∈ F, x ≠ y → LabelCompat x y) ∧ 2 ≤ (F.filter (·.card = 5)).card

private instance : DecidablePred CasesHyp := fun F ↦ by unfold CasesHyp; infer_instance

/-- The conclusion of the case analysis: after a relabelling `π`, `F` is the set of members of
`sparseFacets k` containing `1` or `2`. -/
private def CasesConcl (F : Finset (Finset (Fin 7))) : Prop :=
  ∃ π ∈ syms, ∃ k : Fin 3, (∀ x ∈ F, x.image π.symm ∈ sparseFacets k) ∧
    ∀ s ∈ sparseFacets k, (1 ∈ s ∨ 2 ∈ s) → s.image π ∈ F

private instance : DecidablePred CasesConcl := fun F ↦ by unfold CasesConcl; infer_instance

private def LabellingTail (a₀ b₀ a₁ a₂ a₃ : Finset (Fin 7)) : Prop :=
  ∀ b₁ ∈ cands 1 1, ∀ b₂ ∈ cands 1 2, ∀ b₃ ∈ cands 1 3,
    CasesHyp {a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃} → CasesConcl {a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃}

private instance (a₀ b₀ a₁ a₂ a₃ : Finset (Fin 7)) :
    Decidable (LabellingTail a₀ b₀ a₁ a₂ a₃) := by
  unfold LabellingTail
  infer_instance

private def LabellingWithHeads (a₀ b₀ : Finset (Fin 7)) : Prop :=
  ∀ a₁ ∈ cands 0 1, ∀ a₂ ∈ cands 0 2, ∀ a₃ ∈ cands 0 3, LabellingTail a₀ b₀ a₁ a₂ a₃

private instance (a₀ b₀ : Finset (Fin 7)) : Decidable (LabellingWithHeads a₀ b₀) := by
  unfold LabellingWithHeads
  infer_instance

-- Check the nine choices for the first facet at each apex independently.
private theorem labellingWithHeads_1_1 :
    LabellingWithHeads {1, 4, 5, 6} {2, 4, 5, 6} := by decide +kernel

private theorem labellingWithHeads_1_2 :
    LabellingWithHeads {1, 4, 5, 6} {1, 2, 4, 5, 6} := by decide +kernel

private theorem labellingWithHeads_1_3 :
    LabellingWithHeads {1, 4, 5, 6} {2, 3, 4, 5, 6} := by decide +kernel

private theorem labellingWithHeads_2_1 :
    LabellingWithHeads {1, 2, 4, 5, 6} {2, 4, 5, 6} := by decide +kernel

private theorem labellingWithHeads_2_2 :
    LabellingWithHeads {1, 2, 4, 5, 6} {1, 2, 4, 5, 6} := by decide +kernel

private theorem labellingWithHeads_2_3 :
    LabellingWithHeads {1, 2, 4, 5, 6} {2, 3, 4, 5, 6} := by decide +kernel

private theorem labellingWithHeads_3_1 :
    LabellingWithHeads {0, 1, 4, 5, 6} {2, 4, 5, 6} := by decide +kernel

private theorem labellingWithHeads_3_2 :
    LabellingWithHeads {0, 1, 4, 5, 6} {1, 2, 4, 5, 6} := by decide +kernel

private theorem labellingWithHeads_3_3 :
    LabellingWithHeads {0, 1, 4, 5, 6} {2, 3, 4, 5, 6} := by decide +kernel

/-- The case analysis on the label sets. -/
private theorem labelling_cases : ∀ a₀ ∈ cands 0 0, ∀ a₁ ∈ cands 0 1, ∀ a₂ ∈ cands 0 2,
    ∀ a₃ ∈ cands 0 3, ∀ b₀ ∈ cands 1 0, ∀ b₁ ∈ cands 1 1, ∀ b₂ ∈ cands 1 2, ∀ b₃ ∈ cands 1 3,
    CasesHyp {a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃} → CasesConcl {a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃} := by
  intro a₀ ha₀ a₁ ha₁ a₂ ha₂ a₃ ha₃ b₀ hb₀
  have ha : a₀ = {1, 4, 5, 6} ∨ a₀ = {1, 2, 4, 5, 6} ∨ a₀ = {0, 1, 4, 5, 6} := by
    simpa [cands] using ha₀
  have hb : b₀ = {2, 4, 5, 6} ∨ b₀ = {1, 2, 4, 5, 6} ∨ b₀ = {2, 3, 4, 5, 6} := by
    simpa [cands] using hb₀
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact labellingWithHeads_1_1 a₁ ha₁ a₂ ha₂ a₃ ha₃
  · exact labellingWithHeads_1_2 a₁ ha₁ a₂ ha₂ a₃ ha₃
  · exact labellingWithHeads_1_3 a₁ ha₁ a₂ ha₂ a₃ ha₃
  · exact labellingWithHeads_2_1 a₁ ha₁ a₂ ha₂ a₃ ha₃
  · exact labellingWithHeads_2_2 a₁ ha₁ a₂ ha₂ a₃ ha₃
  · exact labellingWithHeads_2_3 a₁ ha₁ a₂ ha₂ a₃ ha₃
  · exact labellingWithHeads_3_1 a₁ ha₁ a₂ ha₂ a₃ ha₃
  · exact labellingWithHeads_3_2 a₁ ha₁ a₂ ha₂ a₃ ha₃
  · exact labellingWithHeads_3_3 a₁ ha₁ a₂ ha₂ a₃ ha₃

private theorem ne_of_pair_mem : ∀ i j : Fin 7, {i, j} ∈ nonEdgeLabels → i ≠ j := by
  decide +kernel

private theorem pair_mem_nonEdgeLabels_iff : ∀ i j : Fin 7, {i, j} ∈ nonEdgeLabels ↔
    (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 3 ∨ i = 3 ∧ j = 2) := by
  decide +kernel

/-- The neighbour labels of `p` and `q`: four labels, with the `nbrSets` as three-element
subsets. -/
private theorem nbr_spec : ∀ v : Fin 2, (∀ j, j ∈ nbr v ↔ j ≠ apexLabel v ∧
    {apexLabel v, j} ∉ nonEdgeLabels) ∧ (nbr v).card = 4 ∧
    ∀ m, nbrSets v m ⊆ nbr v ∧ (nbrSets v m).card = 3 := by
  decide +kernel

/-- A label set through `v ∈ {p, q}` meets the neighbours of `v` in one of the sets `nbrSets v m`,
and is then a candidate for `G_v(nbrSets v m)`. -/
private theorem exists_nbrSets : ∀ v : Fin 2, ∀ s : Finset (Fin 7), LabelAdm s →
    apexLabel v ∈ s → ∃ m : Fin 4, nbr v ∩ s = nbrSets v m := by
  decide +kernel

private theorem mem_cands : ∀ v : Fin 2, ∀ m : Fin 4, ∀ s : Finset (Fin 7), LabelAdm s →
    apexLabel v ∈ s → nbr v ∩ s = nbrSets v m → s ∈ cands v m := by
  decide +kernel

/-- Two candidates for the same facet `G_v(T)` share four labels. -/
private theorem cands_inter : ∀ v : Fin 2, ∀ m : Fin 4, ∀ s ∈ cands v m, ∀ t ∈ cands v m,
    ¬ (s ∩ t).card ≤ 3 := by
  decide +kernel

/-- A label set with five labels contains `p` or `q`: every nonedge pair does. -/
private theorem one_mem_or_two_mem : ∀ s : Finset (Fin 7), LabelAdm s → s.card = 5 →
    1 ∈ s ∨ 2 ∈ s := by
  decide +kernel

/-- The relabellings fix `{p, q}` and preserve the nonedge pairs. -/
private theorem syms_spec : ∀ π ∈ syms, (π 1 = 1 ∨ π 1 = 2) ∧ (π 2 = 1 ∨ π 2 = 2) ∧
    ∀ i j : Fin 7, ({π i, π j} ∈ nonEdgeLabels ↔ {i, j} ∈ nonEdgeLabels) := by
  intro π hπ
  simp only [syms, List.mem_cons, List.not_mem_nil, or_false] at hπ
  rcases hπ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

/-! ### Labelled facets -/

/-- Condition (TZ): every facet has four vertices, or five vertices and nine edges. -/
private abbrev TZ (X : Set E) : Prop :=
  ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard = 4 ∨
    ((extremePoints ℝ (G : Set E)).ncard = 5 ∧ Nat.card {K : Face (G : Set E) // K.rank = 2} = 9)

/-- `σ` enumerates the vertices of `X` injectively, with nonedges exactly
`{0, 1}, {1, 2}, {2, 3}`. -/
private def IsPathLabelling (X : Set E) (σ : Fin 7 → E) : Prop :=
  Function.Injective σ ∧ Set.range σ = extremePoints ℝ X ∧
    ∀ i j : Fin 7, i ≠ j → (¬ IsEdge X (σ i) (σ j) ↔ ({i, j} : Finset (Fin 7)) ∈ nonEdgeLabels)

open Classical in
/-- The labels of the points `σ i` lying in `G`. -/
private noncomputable def faceLabels (σ : Fin 7 → E) (G : Set E) : Finset (Fin 7) :=
  Finset.univ.filter fun i ↦ σ i ∈ G

omit [AddCommGroup E] [Module ℝ E] in
private theorem mem_faceLabels {σ : Fin 7 → E} {G : Set E} {i : Fin 7} :
    i ∈ faceLabels σ G ↔ σ i ∈ G := by
  simp [faceLabels]

/-- The vertices of a face are the images of its labels. -/
private theorem image_faceLabels {σ : Fin 7 → E} (hr : Set.range σ = extremePoints ℝ X)
    (G : Face X) : σ '' ↑(faceLabels σ G) = extremePoints ℝ (G : Set E) := by
  have hV : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ X :=
    G.isFaceOf.extremePoints_eq
  rw [hV]
  ext w
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨mem_faceLabels.1 hi, hr ▸ mem_range_self i⟩
  · rintro ⟨hwG, hw⟩
    rw [← hr] at hw
    obtain ⟨i, rfl⟩ := hw
    exact ⟨i, mem_faceLabels.2 hwG, rfl⟩

omit [AddCommGroup E] [Module ℝ E] in
private theorem ncard_image_coe {σ : Fin 7 → E} (hinj : Function.Injective σ)
    (s : Finset (Fin 7)) : (σ '' ↑s).ncard = s.card := by
  rw [ncard_image_of_injective _ hinj, ncard_coe_finset]

/-- A facet is determined by its labels (`PolytopeSet.eq_of_extremePoints_eq`). -/
private theorem eq_of_faceLabels_eq (hX : PolytopeSet X) {σ : Fin 7 → E}
    (hr : Set.range σ = extremePoints ℝ X) {R G : Face X}
    (h : faceLabels σ R = faceLabels σ G) : R = G := by
  have hRp : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  have hGp : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  exact SetLike.coe_injective (hRp.eq_of_extremePoints_eq hGp
    (by rw [← image_faceLabels hr R, ← image_faceLabels hr G, h]))

/-- Part (a)(iii) on labels: a tetrahedron has pairwise adjacent vertices
(`isEdge_of_ncard_extremePoints_eq`), and a facet of kind Z has exactly one nonedge
(`exists_apexPair_of_bipyramid`). -/
private theorem labelAdm_faceLabels (hX : PolytopeSet X) (hTZ : TZ X) {σ : Fin 7 → E}
    (hσ : IsPathLabelling X σ) {G : Face X} (hG : G.rank = 4) : LabelAdm (faceLabels σ G) := by
  obtain ⟨hinj, hr, hne⟩ := hσ
  have hV := image_faceLabels hr G
  have hcard : (faceLabels σ G).card = (extremePoints ℝ (G : Set E)).ncard := by
    rw [← hV, ncard_image_coe hinj]
  have hmem : ∀ i ∈ faceLabels σ G, σ i ∈ extremePoints ℝ (G : Set E) := fun i hi ↦
    hV ▸ mem_image_of_mem σ hi
  unfold LabelAdm
  rcases hTZ G hG with hG4 | ⟨hG5, hG9⟩
  · refine Or.inl ⟨hcard.trans hG4, fun i hi j hj hij ↦ ?_⟩
    have hij' := ne_of_pair_mem i j hij
    have h3 : finrank ℝ (vectorSpan ℝ (G : Set E)) = 3 :=
      Face.finrank_vectorSpan_of_rank_eq_add_one G hG
    have hGp : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
    exact (hne i j hij').2 hij ((isEdge_face_iff G (extremePoints_subset (hmem i hi))
      (extremePoints_subset (hmem j hj))).1 (hGp.isEdge_of_ncard_extremePoints_eq
        (by rw [hG4, h3]) (hmem i hi) (hmem j hj) (hinj.ne hij')))
  · refine Or.inr ⟨hcard.trans hG5, ?_⟩
    obtain ⟨x, hx, y, hy, hxy, hn, huniq⟩ := exists_apexPair_of_bipyramid hX hG5 hG9
    rw [← hV] at hx hy
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨j, hj, rfl⟩ := hy
    have hij : i ≠ j := fun h ↦ hxy (congrArg σ h)
    refine ⟨i, hi, j, hj, (hne i j hij).1 hn, fun i' hi' j' hj' h' ↦ ?_⟩
    have hij' := ne_of_pair_mem i' j' h'
    rcases huniq (σ i') (hmem i' hi') (σ j') (hmem j' hj') (hinj.ne hij') ((hne i' j' hij').2 h')
      with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hinj h1, hinj h2]
    · rw [hinj h1, hinj h2, Finset.pair_comm]

/-- Parts (a)(ii) and (iv) on labels: two distinct facets `R, G` share at
most three vertices, and `G` does not contain the equator of `R` if `R` has kind Z, since otherwise
the face `R ∩ G` would be `R`. -/
private theorem labelCompat_faceLabels (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hTZ : TZ X) {σ : Fin 7 → E} (hσ : IsPathLabelling X σ) {R G : Face X} (hR : R.rank = 4)
    (hG : G.rank = 4) (hRG : R ≠ G) : LabelCompat (faceLabels σ R) (faceLabels σ G) := by
  obtain ⟨hinj, hr, hne⟩ := hσ
  have hVR := image_faceLabels hr R
  unfold LabelCompat
  refine ⟨?_, fun h5 i hi j hj hij hsub ↦ ?_⟩
  · have h := (ncard_extremePoints_inter_le_three_of_facets hX h4 hTZ hR hG hRG).1
    rwa [← hVR, ← image_faceLabels hr G, ← image_inter hinj, ← Finset.coe_inter,
      ncard_image_coe hinj] at h
  have hij' := ne_of_pair_mem i j hij
  have hR5 : (extremePoints ℝ (R : Set E)).ncard = 5 := by rw [← hVR, ncard_image_coe hinj, h5]
  let K : Face X := ⟨(R : Set E) ∩ G, R.isFaceOf.inter G.isFaceOf⟩
  have hKR : K ≤ R := fun x hx ↦ hx.1
  have hcov : ∀ w ∈ extremePoints ℝ (R : Set E), w ≠ σ i → w ≠ σ j → w ∈ (K : Set E) := by
    intro w hw hwi hwj
    rw [← hVR] at hw
    obtain ⟨l, hl, rfl⟩ := hw
    have hl' : l ∈ faceLabels σ R \ {i, j} := by
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hl, fun h ↦ hwi (h ▸ rfl), fun h ↦ hwj (h ▸ rfl)⟩
    exact ⟨mem_faceLabels.1 hl, mem_faceLabels.1 (hsub hl')⟩
  have hK := eq_of_le_of_forall_mem_of_bipyramid hX h4 hTZ hR hR5 (hVR ▸ mem_image_of_mem σ hi)
    (hVR ▸ mem_image_of_mem σ hj) (hinj.ne hij') ((hne i j hij').2 hij) hKR hcov
  have hle : R ≤ G := fun x hx ↦ by
    have : x ∈ (K : Set E) := by rw [hK]; exact hx
    exact this.2
  rcases eq_or_lt_of_le hle with h' | h'
  · exact hRG h'
  · have := Face.rank_strictMono hX h'
    omega

/-- Part (a)(v) on labels: if the label `i` has the four neighbour labels
`N`, then `σ i` has degree four, and every three-element `T ⊆ N` is `N ∩ ℓ(G)` for a facet `G`
through `σ i` (`existsUnique_facet_inter_neighbours_eq`). -/
private theorem exists_facet_faceLabels_inter (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {σ : Fin 7 → E} (hσ : IsPathLabelling X σ) {i : Fin 7}
    {N : Finset (Fin 7)} (hN : ∀ j, j ∈ N ↔ j ≠ i ∧ ({i, j} : Finset (Fin 7)) ∉ nonEdgeLabels)
    (hN4 : N.card = 4) {T : Finset (Fin 7)} (hT : T ⊆ N ∧ T.card = 3) :
    ∃ G : Face X, G.rank = 4 ∧ i ∈ faceLabels σ G ∧ N ∩ faceLabels σ G = T := by
  obtain ⟨hinj, hr, hne⟩ := hσ
  have hv : σ i ∈ extremePoints ℝ X := hr ▸ mem_range_self i
  have hNe : {w | IsEdge X (σ i) w} = σ '' ↑N := by
    ext w
    constructor
    · intro h
      have hw : w ∈ range σ := by rw [hr]; exact h.mem_extremePoints_right
      obtain ⟨j, rfl⟩ := hw
      have hij : i ≠ j := fun hij ↦ (isEdge_iff_isFaceOf_segment.1 h).1 (hij ▸ rfl)
      exact ⟨j, (hN j).2 ⟨Ne.symm hij, fun h' ↦ (hne i j hij).2 h' h⟩, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨hji, hj'⟩ := (hN j).1 hj
      by_contra h
      exact hj' ((hne i j (Ne.symm hji)).1 h)
  have hdeg : Nat.card {K : Face X // K.rank = 2 ∧ σ i ∈ (K : Set E)} = 4 := by
    rw [hX.natCard_edges_mem_eq_ncard_isEdge hv, hNe, ncard_image_coe hinj, hN4]
  obtain ⟨G, ⟨hG, hvG, hGT⟩, -⟩ := existsUnique_facet_inter_neighbours_eq hX h4 hv hdeg
    (T := σ '' ↑T) (hNe ▸ image_mono (Finset.coe_subset.2 hT.1))
    (by rw [ncard_image_coe hinj, hT.2])
  refine ⟨G, hG, mem_faceLabels.2 hvG, ?_⟩
  rw [hNe, ← image_faceLabels hr G, ← image_inter hinj, ← Finset.coe_inter] at hGT
  exact Finset.coe_injective ((image_injective.2 hinj) hGT)

/-! ### The facets through `p` and `q` -/

/-- Part (c) with the case selection of (d), on labels: for a path
labelling `σ` and `ζ ≥ 2`, a relabelling `π` and a case `k` match the label sets of the facets
through `p` or `q` with the members of `sparseFacets k` containing `1` or `2`. The facets through
`p` are the four `G_p(T)`, and those through `q` the four `G_q(T)`; their label sets are
candidates, pairwise compatible, and two of them have five labels; `labelling_cases` concludes. -/
private theorem exists_syms_sparseFacets (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hTZ : TZ X) {σ : Fin 7 → E}
    (hσ : IsPathLabelling X σ)
    (hζ : 2 ≤ Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2} = 9}) :
    ∃ π ∈ syms, ∃ k : Fin 3,
      (∀ s ∈ sparseFacets k, (1 ∈ s ∨ 2 ∈ s) →
        ∃ G : Face X, G.rank = 4 ∧ faceLabels σ G = s.image π) ∧
      ∀ G : Face X, G.rank = 4 → (1 ∈ faceLabels σ G ∨ 2 ∈ faceLabels σ G) →
        (faceLabels σ G).image π.symm ∈ sparseFacets k := by
  classical
  -- the four facets `G_v(T)` through each `v ∈ {p, q}`
  choose P hP hPv hPT using fun v m ↦ exists_facet_faceLabels_inter hX h4 hσ (nbr_spec v).1
    (nbr_spec v).2.1 ((nbr_spec v).2.2 m)
  have hcands : ∀ v m, faceLabels σ (P v m) ∈ cands v m := fun v m ↦
    mem_cands v m _ (labelAdm_faceLabels hX hTZ hσ (hP v m)) (hPv v m) (hPT v m)
  -- two facets through `v` with the same neighbours share four vertices, so are equal
  have hall : ∀ v, ∀ G : Face X, G.rank = 4 → apexLabel v ∈ faceLabels σ G → ∃ m, G = P v m := by
    intro v G hG hv
    have hadm := labelAdm_faceLabels hX hTZ hσ hG
    obtain ⟨m, hm⟩ := exists_nbrSets v _ hadm hv
    exact ⟨m, Classical.byContradiction fun hne ↦ cands_inter v m _ (mem_cands v m _ hadm hv hm)
      _ (hcands v m) (labelCompat_faceLabels hX h4 hTZ hσ hG (hP v m) hne).1⟩
  set F : Finset (Finset (Fin 7)) := {faceLabels σ (P 0 0), faceLabels σ (P 0 1),
    faceLabels σ (P 0 2), faceLabels σ (P 0 3), faceLabels σ (P 1 0), faceLabels σ (P 1 1),
    faceLabels σ (P 1 2), faceLabels σ (P 1 3)} with hF
  have hmemF : ∀ G : Face X, G.rank = 4 → (1 ∈ faceLabels σ G ∨ 2 ∈ faceLabels σ G) →
      faceLabels σ G ∈ F := by
    rintro G hG (h1 | h2)
    · obtain ⟨m, rfl⟩ := hall 0 G hG h1
      fin_cases m <;> simp [hF]
    · obtain ⟨m, rfl⟩ := hall 1 G hG h2
      fin_cases m <;> simp [hF]
  have hFG : ∀ x ∈ F, ∃ G : Face X, G.rank = 4 ∧ faceLabels σ G = x := by
    intro x hx
    simp only [hF, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, hP _ _, rfl⟩
  have hcompat : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → LabelCompat x y := by
    intro x hx y hy hxy
    obtain ⟨G, hG, rfl⟩ := hFG x hx
    obtain ⟨G', hG', rfl⟩ := hFG y hy
    exact labelCompat_faceLabels hX h4 hTZ hσ hG hG' fun h ↦ hxy (h ▸ rfl)
  -- every facet of kind Z passes through `p` or `q`, so `ζ ≤ |{x ∈ F | |x| = 5}|`
  have hfive : 2 ≤ (F.filter (·.card = 5)).card := by
    refine hζ.trans ?_
    have hcard : ∀ G : Face X, (faceLabels σ G).card = (extremePoints ℝ (G : Set E)).ncard :=
      fun G ↦ by rw [← image_faceLabels hσ.2.1 G, ncard_image_coe hσ.1]
    let f : {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
        Nat.card {K : Face (G : Set E) // K.rank = 2} = 9} → F.filter (·.card = 5) :=
      fun G ↦ ⟨faceLabels σ G.val, Finset.mem_filter.2 ⟨hmemF G.val G.property.1
        (one_mem_or_two_mem _ (labelAdm_faceLabels hX hTZ hσ G.property.1)
            ((hcard G.val).trans G.property.2.1)),
        (hcard G.val).trans G.property.2.1⟩⟩
    have hf : Function.Injective f := fun G G' h ↦
      Subtype.ext (eq_of_faceLabels_eq hX hσ.2.1 (congrArg Subtype.val h))
    have := Nat.card_le_card_of_injective f hf
    rwa [Nat.card_eq_finsetCard] at this
  obtain ⟨π, hπ, k, hk1, hk2⟩ := labelling_cases _ (hcands 0 0) _ (hcands 0 1) _ (hcands 0 2)
    _ (hcands 0 3) _ (hcands 1 0) _ (hcands 1 1) _ (hcands 1 2) _ (hcands 1 3) ⟨hcompat, hfive⟩
  exact ⟨π, hπ, k, fun s hs h12 ↦ hFG _ (hk2 s hs h12), fun G hG h12 ↦ hk1 _ (hmemF G hG h12)⟩

/-- The path labelling: by the nonedge path the vertices are `a, p, q, b` and three more `c₁, c₂,
c₃`, and the
nonedges are `{a, p}, {p, q}, {q, b}` (`exists_path_nonEdges_of_seven_eighteen`). -/
private theorem exists_isPathLabelling (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h7 : (extremePoints ℝ X).ncard = 7)
    (h18 : Nat.card {K : Face X // K.rank = 2} = 18) (hTZ : TZ X) :
    ∃ σ : Fin 7 → E, IsPathLabelling X σ := by
  obtain ⟨a, p, q, b, ha, hp, hq, hb, hap, haq, hab, hpq, hpb, hqb, hnap, hnpq, hnqb, hall⟩ :=
    exists_path_nonEdges_of_seven_eighteen hX h4 h7 h18 hTZ
  have hsub : ({a, p, q, b} : Set E) ⊆ extremePoints ℝ X :=
    insert_subset ha (insert_subset hp (insert_subset hq (singleton_subset_iff.2 hb)))
  have hC : (extremePoints ℝ X \ {a, p, q, b}).ncard = 3 := by
    rw [ncard_sdiff hsub (toFinite _), h7, ncard_insert_of_notMem (by simp [hap, haq, hab]),
      ncard_insert_of_notMem (by simp [hpq, hpb]), ncard_pair hqb]
  obtain ⟨c₁, c₂, c₃, -, -, -, hCeq⟩ := ncard_eq_three.1 hC
  set σ : Fin 7 → E := ![a, p, q, b, c₁, c₂, c₃] with hσdef
  have hr : Set.range σ = extremePoints ℝ X := by
    rw [← union_sdiff_cancel hsub, hCeq, hσdef]
    simp only [Matrix.range_cons, Matrix.range_empty, union_empty]
    ext w
    simp only [mem_union, mem_singleton_iff, mem_insert_iff]
    tauto
  have hinj : Function.Injective σ := by
    have hbij := (rangeFactorization_surjective (f := σ)).bijective_of_nat_card_le (by
      rw [Nat.card_coe_set_eq, hr, h7, Nat.card_eq_fintype_card, Fintype.card_fin])
    exact fun i j h ↦ hbij.1 (Subtype.ext h)
  have hmem : ∀ i, σ i ∈ extremePoints ℝ X := fun i ↦ hr ▸ mem_range_self i
  have e0 : σ 0 = a := rfl
  have e1 : σ 1 = p := rfl
  have e2 : σ 2 = q := rfl
  have e3 : σ 3 = b := rfl
  refine ⟨σ, hinj, hr, fun i j hij ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · rw [pair_mem_nonEdgeLabels_iff]
    rcases hall _ (hmem i) _ (hmem j) (hinj.ne hij) h with h' | h' | h' <;>
      rcases pair_eq_pair_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Or.inl ⟨hinj (h1.trans e0.symm), hinj (h2.trans e1.symm)⟩)
    · exact Or.inl (Or.inr ⟨hinj (h1.trans e1.symm), hinj (h2.trans e0.symm)⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨hinj (h1.trans e1.symm), hinj (h2.trans e2.symm)⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨hinj (h1.trans e2.symm), hinj (h2.trans e1.symm)⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hinj (h1.trans e2.symm), hinj (h2.trans e3.symm)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hinj (h1.trans e3.symm), hinj (h2.trans e2.symm)⟩))
  · rw [pair_mem_nonEdgeLabels_iff] at h
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hnap
    · exact fun h ↦ hnap h.symm
    · exact hnpq
    · exact fun h ↦ hnpq h.symm
    · exact hnqb
    · exact fun h ↦ hnqb h.symm

/-! ### The labelling -/

/-- **(c)**, with the case selection of (d): let `X` be a polytope of
dimension `4` with seven vertices and eighteen edges whose facets are tetrahedra or triangular
bipyramids (five vertices, nine edges), `ζ ∈ {2, 3}` of them bipyramids. Then the vertices can be
labelled `σ = (a, p, q, b, c₁, c₂, c₃)` so that the nonedges are `{a, p}, {p, q}, {q, b}`, every
member of the list `sparseFacets k` (case I, II or III) containing `p = 1` or `q = 2` is the vertex
set of a facet, and every facet through `p` or `q`, and every bipyramid, has a listed vertex set.

The bipyramids have the nonedges as apex pairs, so they pass through `p` or `q`. The facets through
`p` are the `G_p(T)`, `T ∈ {C, bC₁, bC₂, bC₃}`, of vertex sets `pC` or `pqC = M`, and `pbCₘ` or
`apbCₘ = Z₁` for at most one `m = i`; symmetrically at `q`, with `qbaCⱼ = Z₂`, `j ≠ i`
(`exists_syms_sparseFacets`). Exchanging `(a, p)` with `(b, q)` and renumbering `C` gives one of
the three cases. -/
theorem exists_sparseFacets_labelling_pq (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h7 : (extremePoints ℝ X).ncard = 7)
    (h18 : Nat.card {K : Face X // K.rank = 2} = 18)
    (hTZ : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard = 4 ∨
      ((extremePoints ℝ (G : Set E)).ncard = 5 ∧ Nat.card {K : Face (G : Set E) // K.rank = 2} = 9))
    (hζ : Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
        Nat.card {K : Face (G : Set E) // K.rank = 2} = 9} = 2 ∨
      Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
        Nat.card {K : Face (G : Set E) // K.rank = 2} = 9} = 3) :
    ∃ (σ : Fin 7 → E) (k : Fin 3), Function.Injective σ ∧ Set.range σ = extremePoints ℝ X ∧
      (∀ i j : Fin 7, i ≠ j → (¬ IsEdge X (σ i) (σ j) ↔
        ({i, j} : Finset (Fin 7)) ∈ ({{0, 1}, {1, 2}, {2, 3}} : Finset (Finset (Fin 7))))) ∧
      (∀ s ∈ sparseFacets k, (1 ∈ s ∨ 2 ∈ s) →
        ∃ G : Face X, G.rank = 4 ∧ extremePoints ℝ (G : Set E) = σ '' ↑s) ∧
      ∀ G : Face X, G.rank = 4 → (σ 1 ∈ (G : Set E) ∨ σ 2 ∈ (G : Set E) ∨
        (extremePoints ℝ (G : Set E)).ncard = 5) →
        ∃ s ∈ sparseFacets k, extremePoints ℝ (G : Set E) = σ '' ↑s := by
  obtain ⟨σ, hσ⟩ := exists_isPathLabelling hX h4 h7 h18 hTZ
  obtain ⟨π, hπ, k, hk1, hk2⟩ :=
    exists_syms_sparseFacets hX h4 hTZ hσ (by rcases hζ with h | h <;> omega)
  obtain ⟨hπ1, hπ2, hπne⟩ := syms_spec π hπ
  obtain ⟨hinj, hr, hne⟩ := hσ
  refine ⟨σ ∘ π, k, hinj.comp π.injective, by rw [range_comp, π.range_eq_univ, image_univ, hr],
    fun i j hij ↦ ?_, fun s hs h12 ↦ ?_, fun G hG h12 ↦ ?_⟩
  · rw [← hπne i j]
    exact hne (π i) (π j) (π.injective.ne hij)
  · obtain ⟨G, hG, hGs⟩ := hk1 s hs h12
    refine ⟨G, hG, ?_⟩
    rw [← image_faceLabels hr G, hGs, Finset.coe_image, image_comp]
  · have h12' : 1 ∈ faceLabels σ G ∨ 2 ∈ faceLabels σ G := by
      rcases h12 with h | h | h
      · have h : σ (π 1) ∈ (G : Set E) := h
        rcases hπ1 with e | e
        · exact Or.inl (mem_faceLabels.2 (e ▸ h))
        · exact Or.inr (mem_faceLabels.2 (e ▸ h))
      · have h : σ (π 2) ∈ (G : Set E) := h
        rcases hπ2 with e | e
        · exact Or.inl (mem_faceLabels.2 (e ▸ h))
        · exact Or.inr (mem_faceLabels.2 (e ▸ h))
      · refine one_mem_or_two_mem _ (labelAdm_faceLabels hX hTZ ⟨hinj, hr, hne⟩ hG) ?_
        rw [← image_faceLabels hr G, ncard_image_coe hinj] at h
        exact h
    refine ⟨_, hk2 G hG h12', ?_⟩
    rw [Finset.coe_image, image_comp, Equiv.image_symm_image, image_faceLabels hr G]

end KalaiD5.PolytopeSet
