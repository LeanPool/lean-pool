/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.Ledger
public import LeanPool.KalaiD5.Geometry.Balinski
public import LeanPool.KalaiD5.Geometry.ComplementaryRestriction
public import LeanPool.KalaiD5.Rigidity.BarCount

/-!
# Complementary triangles in a six-vertex three-polytope

Write `V(F)` for `extremePoints ℝ F`. A *triangle* of `K` is a face of rank `3` with three
vertices; a *complementary pair* of triangles has disjoint vertex sets.

* (a) `PolytopeSet.eleven_le_natCard_edges_of_complementary_triangles`: a three-polytope `K` with
  six vertices and two different complementary pairs `{T₁, T₁'} ≠ {T₂, T₂'}` of triangles has at
  least eleven edges.
  Step 1: `V(K) = V(T₁) ⊔ V(T₁') = V(T₂) ⊔ V(T₂')`, and a face is determined by its vertex set
  (`PolytopeSet.eq_of_extremePoints_eq`), so `|V(T₁) ∩ V(T₂)| ∉ {0, 3}`; after exchanging `T₂` and
  `T₂'` it is `1`. This gives `V(T₁) ∩ V(T₂) = {p}`, `A = V(T₁) ∩ V(T₂')` and
  `B = V(T₁') ∩ V(T₂)` with two vertices each, and `V(T₁') ∩ V(T₂') = {p'}`.
  Step 2: any two vertices of a triangle span an edge
  (`PolytopeSet.isEdge_of_ncard_extremePoints_eq`), which is an edge of `K` (`Face.ofFace`); this
  gives ten edges, none from `A` to `B`.
  Step 3: Balinski's theorem (`PolytopeSet.reflTransGen_isEdge_of_card_lt`, `S = {p, p'}`, `2 < 3`)
  joins `A` to `B` by an edge path avoiding `p, p'`, whose vertices lie in `A ∪ B`; one of its edges
  leaves `A`, so it ends in `B`. Distinct vertex pairs of edges are distinct edges
  (`PolytopeSet.ncard_edgeBars`), so `f₁(K) ≥ 11`.
* (c) `PolytopeSet.six_lt_natCard_twoFaces_of_complementary`: in a four-polytope with eight
  vertices and a family `M` of at least two complementary tetrahedral pairs of facets, no facet in
  two different pairs, every facet `R` with six vertices has more than six `2`-faces. The pairs
  restrict to complementary triangle pairs of `R` (`exists_complementary_restriction`), which differ
  (`sym2_eq_of_complementary_of_inter_eq`), and (a) with Euler's relation (`euler_three`) gives
  `f₂(R) = f₁(R) - 4 ≥ 7`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- An `r`-path from a point of `A` to a point outside `A` has a step leaving `A`. -/
private theorem exists_step_of_reflTransGen {α : Type*} {r : α → α → Prop} {A : Set α} {a b : α}
    (h : Relation.ReflTransGen r a b) (ha : a ∈ A) (hb : b ∉ A) :
    ∃ u v, r u v ∧ u ∈ A ∧ v ∉ A := by
  induction h with
  | refl => exact absurd ha hb
  | @tail c d _ hcd ih =>
    by_cases hc : c ∈ A
    · exact ⟨c, d, hcd, hc, hb⟩
    · exact ih hc

/-- If `U ⊆ W ∪ W'` with `W`, `W'` disjoint, then `|U ∩ W| + |U ∩ W'| = |U|`. -/
private theorem ncard_inter_add_ncard_inter {α : Type*} {U W W' : Set α} (hU : U.Finite)
    (hsub : U ⊆ W ∪ W') (hd : Disjoint W W') : (U ∩ W).ncard + (U ∩ W').ncard = U.ncard := by
  rw [← ncard_union_eq (hd.mono inter_subset_right inter_subset_right)
    (hU.subset inter_subset_left) (hU.subset inter_subset_left), ← inter_union_distrib_left,
    inter_eq_left.2 hsub]

namespace PolytopeSet

variable {X : Set E}

/-- The vertices of a face `G` of `X` are vertices of `X`. -/
private theorem extremePoints_face_subset (G : Face X) :
    extremePoints ℝ (G : Set E) ⊆ extremePoints ℝ X := fun _ hx ↦
  ((Set.ext_iff.1 G.isFaceOf.extremePoints_eq _).1 hx).2

/-- A face of a polytope is determined by its vertex set. -/
private theorem coe_eq_of_extremePoints_eq (hX : PolytopeSet X) {G H : Face X}
    (h : extremePoints ℝ (G : Set E) = extremePoints ℝ (H : Set E)) : (G : Set E) = H :=
  (G.isFaceOf.polytopeSet hX).eq_of_extremePoints_eq (H.isFaceOf.polytopeSet hX) h

/-- **Step 2** of the complementary triangles lemma (a): any two distinct vertices of a triangle `T`
of `X` (a face of rank `3` with three vertices) span an edge of `X`. `T` is a polygon with
`dim T + 1` vertices (`isEdge_of_ncard_extremePoints_eq`), and an edge of `T` is an edge of `X`
(`Face.ofFace`). -/
private theorem pairwise_isEdge_of_triangle (hX : PolytopeSet X) {T : Face X}
    (hT : T.rank = 3 ∧ (extremePoints ℝ (T : Set E)).ncard = 3) :
    (extremePoints ℝ (T : Set E)).Pairwise (IsEdge X) := by
  intro x hx y hy hxy
  have h2 : finrank ℝ (vectorSpan ℝ (T : Set E)) = 2 :=
    T.finrank_vectorSpan_of_rank_eq_add_one (k := 2) hT.1
  have hTp : PolytopeSet (T : Set E) := T.isFaceOf.polytopeSet hX
  obtain ⟨G, hG, hGs⟩ := hTp.isEdge_of_ncard_extremePoints_eq (by rw [h2, hT.2]) hx hy hxy
  exact ⟨T.ofFace G, hG, hGs⟩

/-- Two vertex-disjoint triangles of a polytope with six vertices partition its vertex set. -/
private theorem union_eq_of_complementary (hX : PolytopeSet X) (h6 : (extremePoints ℝ X).ncard = 6)
    {T T' : Face X} (hT : (extremePoints ℝ (T : Set E)).ncard = 3)
    (hT' : (extremePoints ℝ (T' : Set E)).ncard = 3)
    (hd : Disjoint (extremePoints ℝ (T : Set E)) (extremePoints ℝ (T' : Set E))) :
    extremePoints ℝ (T : Set E) ∪ extremePoints ℝ (T' : Set E) = extremePoints ℝ X := by
  have hfin := hX.extremePoints_finite
  refine eq_of_subset_of_ncard_le (union_subset (extremePoints_face_subset T)
    (extremePoints_face_subset T')) ?_ hfin
  rw [ncard_union_eq hd (hfin.subset (extremePoints_face_subset T))
    (hfin.subset (extremePoints_face_subset T')), hT, hT', h6]

/-- **Step 1** of the complementary triangles lemma (a): two complementary pairs of faces whose
first
members have the same vertex set are the same unordered pair. -/
private theorem sym2_eq_of_extremePoints_eq (hX : PolytopeSet X) {T T' U U' : Face X}
    (hT : extremePoints ℝ (T : Set E) ∪ extremePoints ℝ (T' : Set E) = extremePoints ℝ X)
    (hdT : Disjoint (extremePoints ℝ (T : Set E)) (extremePoints ℝ (T' : Set E)))
    (hU : extremePoints ℝ (U : Set E) ∪ extremePoints ℝ (U' : Set E) = extremePoints ℝ X)
    (hdU : Disjoint (extremePoints ℝ (U : Set E)) (extremePoints ℝ (U' : Set E)))
    (h : extremePoints ℝ (T : Set E) = extremePoints ℝ (U : Set E)) :
    s((T : Set E), (T' : Set E)) = s((U : Set E), (U' : Set E)) := by
  have h' : extremePoints ℝ (T' : Set E) = extremePoints ℝ (U' : Set E) := by
    rw [← hdT.sdiff_eq_right, ← union_sdiff_left, hT, h, ← hU, union_sdiff_left,
      hdU.sdiff_eq_right]
  rw [coe_eq_of_extremePoints_eq hX h, coe_eq_of_extremePoints_eq hX h']

/-- **Steps 2 and 3** of the complementary triangles lemma (a), on vertex sets. Let `X` be a
three-polytope whose vertex set is split as `V₁ ⊔ V₁'` and as `W ⊔ W'` into sets of three
vertices, any two vertices in one of the four sets spanning an edge, with `V₁ ∩ W = {p}`. Then
`A = V₁ ∩ W'` and `B = W ∩ V₁'` have two vertices and `V₁' ∩ W' = {p'}`; Balinski's theorem with
`S = {p, p'}` gives an edge `[u, v]` with `u ∈ A`, `v ∈ B`, and with `u' ∈ A`, `v' ∈ B` the other
vertices, the eleven pairs below span distinct edges. -/
private theorem eleven_le_natCard_edges_of_partition (hX : PolytopeSet X)
    (h3 : finrank ℝ (vectorSpan ℝ X) = 3) {V₁ V₁' W W' : Set E}
    (hV : V₁ ∪ V₁' = extremePoints ℝ X) (hW : W ∪ W' = extremePoints ℝ X)
    (hdV : Disjoint V₁ V₁') (hdW : Disjoint W W') (hV₁ : V₁.ncard = 3) (hV₁' : V₁'.ncard = 3)
    (hW₁ : W.ncard = 3) (hE₁ : V₁.Pairwise (IsEdge X)) (hE₁' : V₁'.Pairwise (IsEdge X))
    (hEW : W.Pairwise (IsEdge X)) (hEW' : W'.Pairwise (IsEdge X)) (h1 : (V₁ ∩ W).ncard = 1) :
    11 ≤ Nat.card {K : Face X // K.rank = 2} := by
  classical
  have hfin := hX.extremePoints_finite
  have hV₁f : V₁.Finite := hfin.subset (hV ▸ subset_union_left)
  have hV₁'f : V₁'.Finite := hfin.subset (hV ▸ subset_union_right)
  have hWf : W.Finite := hfin.subset (hW ▸ subset_union_left)
  -- Step 1 on vertex sets: the four intersections have sizes `1, 2, 2, 1`
  have hA := ncard_inter_add_ncard_inter hV₁f (hW ▸ hV ▸ subset_union_left) hdW
  have hB := ncard_inter_add_ncard_inter hWf (hV ▸ hW ▸ subset_union_left) hdV
  have hP' := ncard_inter_add_ncard_inter hV₁'f (hW ▸ hV ▸ subset_union_right) hdW
  rw [inter_comm W V₁] at hB
  rw [inter_comm V₁' W] at hP'
  obtain ⟨p, hp⟩ := ncard_eq_one.1 h1
  obtain ⟨p', hp'⟩ := ncard_eq_one.1 (show (V₁' ∩ W').ncard = 1 by omega)
  have hpm : p ∈ V₁ ∩ W := hp ▸ mem_singleton p
  have hp'm : p' ∈ V₁' ∩ W' := hp' ▸ mem_singleton p'
  -- every vertex is `p`, `p'`, or lies in `A` or in `B`
  have hcover : ∀ x ∈ extremePoints ℝ X, x = p ∨ x = p' ∨ x ∈ V₁ ∩ W' ∨ x ∈ W ∩ V₁' := by
    intro x hx
    have hxV := hV ▸ hx
    have hxW := hW ▸ hx
    rcases hxV with h | h <;> rcases hxW with h' | h'
    · exact Or.inl (eq_of_mem_singleton (hp ▸ mem_inter h h'))
    · exact Or.inr (Or.inr (Or.inl ⟨h, h'⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h', h⟩))
    · exact Or.inr (Or.inl (eq_of_mem_singleton (hp' ▸ mem_inter h h')))
  -- the distinctness facts
  have hpp' : p ≠ p' := hdV.ne_of_mem hpm.1 hp'm.1
  have hAp : ∀ x ∈ V₁ ∩ W', x ≠ p := fun x hx ↦ (hdW.ne_of_mem hpm.2 hx.2).symm
  have hAp' : ∀ x ∈ V₁ ∩ W', x ≠ p' := fun x hx ↦ hdV.ne_of_mem hx.1 hp'm.1
  have hBp : ∀ y ∈ W ∩ V₁', y ≠ p := fun y hy ↦ (hdV.ne_of_mem hpm.1 hy.2).symm
  have hBp' : ∀ y ∈ W ∩ V₁', y ≠ p' := fun y hy ↦ hdW.ne_of_mem hy.1 hp'm.2
  have hAB : ∀ x ∈ V₁ ∩ W', ∀ y ∈ W ∩ V₁', x ≠ y := fun x hx y hy ↦ hdV.ne_of_mem hx.1 hy.2
  -- Step 3: Balinski's theorem with `S = {p, p'}` gives an edge from `A` to `B`
  obtain ⟨a₀, ha₀⟩ := nonempty_of_ncard_ne_zero (show (V₁ ∩ W').ncard ≠ 0 by omega)
  obtain ⟨b₀, hb₀⟩ := nonempty_of_ncard_ne_zero (show (W ∩ V₁').ncard ≠ 0 by omega)
  have hS : ({p, p'} : Finset E).card < finrank ℝ (vectorSpan ℝ X) :=
    h3 ▸ Finset.card_le_two.trans_lt (by norm_num)
  have hpath := hX.reflTransGen_isEdge_of_card_lt {p, p'} hS
    (hV ▸ mem_union_left _ ha₀.1) (hV ▸ mem_union_right _ hb₀.2)
    (by simp [hAp a₀ ha₀, hAp' a₀ ha₀]) (by simp [hBp b₀ hb₀, hBp' b₀ hb₀])
  obtain ⟨u, v, ⟨huv, -, hvS⟩, hu, hvA⟩ :=
    exists_step_of_reflTransGen hpath ha₀ fun h ↦ hAB b₀ h b₀ hb₀ rfl
  have hv : v ∈ W ∩ V₁' := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvS
    rcases hcover v huv.mem_extremePoints_right with h | h | h | h
    · exact absurd h hvS.1
    · exact absurd h hvS.2
    · exact absurd h hvA
    · exact h
  obtain ⟨u', hu', hu'u⟩ := exists_ne_of_one_lt_ncard (show 1 < (V₁ ∩ W').ncard by omega) u
  obtain ⟨v', hv', hv'v⟩ := exists_ne_of_one_lt_ncard (show 1 < (W ∩ V₁').ncard by omega) v
  -- Step 2 and the count: eleven distinct vertex pairs of edges
  set L : Finset (Sym2 E) := {s(p, u), s(p, u'), s(u, u'), s(p', v), s(p', v'), s(v, v'),
    s(p, v), s(p, v'), s(p', u), s(p', u'), s(u, v)} with hL
  have hcard : L.card = 11 := by
    have h1 := hAp u hu
    have h2 := hAp u' hu'
    have h3 := hAp' u hu
    have h4 := hAp' u' hu'
    have h5 := hBp v hv
    have h6 := hBp v' hv'
    have h7 := hBp' v hv
    have h8 := hBp' v' hv'
    have h9 := hAB u hu v hv
    have h10 := hAB u hu v' hv'
    have h11 := hAB u' hu' v hv
    have h12 := hAB u' hu' v' hv'
    simp [hL, Finset.card_insert_of_notMem, hpp', hpp'.symm, hu'u, hu'u.symm, hv'v, hv'v.symm,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h1.symm, h2.symm, h3.symm, h4.symm,
      h5.symm, h6.symm, h7.symm, h8.symm, h9.symm, h10.symm, h11.symm, h12.symm]
  have hsub : (L : Set (Sym2 E)) ⊆ edgeBars X := by
    intro z hz
    simp only [hL, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, _, rfl, hE₁ hpm.1 hu.1 (hAp u hu).symm⟩
    · exact ⟨_, _, rfl, hE₁ hpm.1 hu'.1 (hAp u' hu').symm⟩
    · exact ⟨_, _, rfl, hE₁ hu.1 hu'.1 hu'u.symm⟩
    · exact ⟨_, _, rfl, hE₁' hp'm.1 hv.2 (hBp' v hv).symm⟩
    · exact ⟨_, _, rfl, hE₁' hp'm.1 hv'.2 (hBp' v' hv').symm⟩
    · exact ⟨_, _, rfl, hE₁' hv.2 hv'.2 hv'v.symm⟩
    · exact ⟨_, _, rfl, hEW hpm.2 hv.1 (hBp v hv).symm⟩
    · exact ⟨_, _, rfl, hEW hpm.2 hv'.1 (hBp v' hv').symm⟩
    · exact ⟨_, _, rfl, hEW' hp'm.2 hu.2 (hAp' u hu).symm⟩
    · exact ⟨_, _, rfl, hEW' hp'm.2 hu'.2 (hAp' u' hu').symm⟩
    · exact ⟨_, _, rfl, huv⟩
  have hfinE : (edgeBars X).Finite := by
    refine ((hfin.prod hfin).image fun q : E × E ↦ s(q.1, q.2)).subset ?_
    rintro _ ⟨x, y, rfl, h⟩
    exact ⟨(x, y), ⟨h.symm.mem_extremePoints_right, h.mem_extremePoints_right⟩, rfl⟩
  rw [← hX.ncard_edgeBars, ← hcard, ← ncard_coe_finset]
  exact ncard_le_ncard hsub hfinE

end PolytopeSet

/-- Part (a): two distinct complementary triangle pairs of a
six-vertex three-polytope force eleven edges (Balinski). -/
theorem PolytopeSet.eleven_le_natCard_edges_of_complementary_triangles {X : Set E}
    (hX : PolytopeSet X) (h3 : finrank ℝ (vectorSpan ℝ X) = 3)
    (h6 : (extremePoints ℝ X).ncard = 6) {T₁ T₁' T₂ T₂' : Face X}
    (h₁ : T₁.rank = 3 ∧ (extremePoints ℝ (T₁ : Set E)).ncard = 3)
    (h₁' : T₁'.rank = 3 ∧ (extremePoints ℝ (T₁' : Set E)).ncard = 3)
    (h₂ : T₂.rank = 3 ∧ (extremePoints ℝ (T₂ : Set E)).ncard = 3)
    (h₂' : T₂'.rank = 3 ∧ (extremePoints ℝ (T₂' : Set E)).ncard = 3)
    (hd₁ : Disjoint (extremePoints ℝ (T₁ : Set E)) (extremePoints ℝ (T₁' : Set E)))
    (hd₂ : Disjoint (extremePoints ℝ (T₂ : Set E)) (extremePoints ℝ (T₂' : Set E)))
    (hne : s((T₁ : Set E), (T₁' : Set E)) ≠ s((T₂ : Set E), (T₂' : Set E))) :
    11 ≤ Nat.card {K : Face X // K.rank = 2} := by
  have hfin := hX.extremePoints_finite
  have hV := hX.union_eq_of_complementary h6 h₁.2 h₁'.2 hd₁
  have hW := hX.union_eq_of_complementary h6 h₂.2 h₂'.2 hd₂
  have hV₁f : (extremePoints ℝ (T₁ : Set E)).Finite := hfin.subset (hV ▸ subset_union_left)
  -- Step 1: `|V(T₁) ∩ V(T₂)| + |V(T₁) ∩ V(T₂')| = 3`, and neither summand is `3`
  have hsum := ncard_inter_add_ncard_inter hV₁f (hW ▸ hV ▸ subset_union_left) hd₂
  have hn3 : ∀ {U U' : Face X}, (extremePoints ℝ (U : Set E)).ncard = 3 →
      extremePoints ℝ (U : Set E) ∪ extremePoints ℝ (U' : Set E) = extremePoints ℝ X →
      Disjoint (extremePoints ℝ (U : Set E)) (extremePoints ℝ (U' : Set E)) →
      s((T₁ : Set E), (T₁' : Set E)) ≠ s((U : Set E), (U' : Set E)) →
      (extremePoints ℝ (T₁ : Set E) ∩ extremePoints ℝ (U : Set E)).ncard ≠ 3 := by
    intro U U' hU hUU' hdU hTU h
    have hUf : (extremePoints ℝ (U : Set E)).Finite := hfin.subset (hUU' ▸ subset_union_left)
    have hT3 := h₁.2
    have e1 := eq_of_subset_of_ncard_le
      (inter_subset_left (t := extremePoints ℝ (U : Set E))) (by omega) hV₁f
    have e2 := eq_of_subset_of_ncard_le
      (inter_subset_right (s := extremePoints ℝ (T₁ : Set E))) (by omega) hUf
    exact hTU (hX.sym2_eq_of_extremePoints_eq hV hd₁ hUU' hdU (e1.symm.trans e2))
  have hn := hn3 h₂.2 hW hd₂ hne
  have hm := hn3 h₂'.2 ((union_comm _ _).trans hW) hd₂.symm
    (by rwa [Sym2.eq_swap (a := (T₂' : Set E))])
  rcases (show (extremePoints ℝ (T₁ : Set E) ∩ extremePoints ℝ (T₂ : Set E)).ncard = 1 ∨
      (extremePoints ℝ (T₁ : Set E) ∩ extremePoints ℝ (T₂' : Set E)).ncard = 1 by omega)
    with h1 | h1
  · exact hX.eleven_le_natCard_edges_of_partition h3 hV hW hd₁ hd₂ h₁.2 h₁'.2 h₂.2
      (hX.pairwise_isEdge_of_triangle h₁) (hX.pairwise_isEdge_of_triangle h₁')
      (hX.pairwise_isEdge_of_triangle h₂) (hX.pairwise_isEdge_of_triangle h₂') h1
  · exact hX.eleven_le_natCard_edges_of_partition h3 hV ((union_comm _ _).trans hW) hd₁ hd₂.symm
      h₁.2 h₁'.2 h₂'.2 (hX.pairwise_isEdge_of_triangle h₁) (hX.pairwise_isEdge_of_triangle h₁')
      (hX.pairwise_isEdge_of_triangle h₂') (hX.pairwise_isEdge_of_triangle h₂) h1

/-- Part (c): with two complementary tetrahedral pairs, every
six-vertex facet of an eight-vertex four-polytope has positive moment. -/
theorem PolytopeSet.six_lt_natCard_twoFaces_of_complementary {X : Set E} (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h8 : (extremePoints ℝ X).ncard = 8)
    (M : Finset (Face X × Face X))
    (hM : ∀ p ∈ M, p.1.rank = 4 ∧ p.2.rank = 4 ∧ (extremePoints ℝ (p.1 : Set E)).ncard = 4 ∧
      (extremePoints ℝ (p.2 : Set E)).ncard = 4 ∧
      Disjoint (extremePoints ℝ (p.1 : Set E)) (extremePoints ℝ (p.2 : Set E)))
    (hMM : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)
    (h2 : 2 ≤ M.card) {R : Face X} (hR : R.rank = 4)
    (hR6 : (extremePoints ℝ (R : Set E)).ncard = 6) :
    6 < Nat.card {C : Face (R : Set E) // C.rank = 3} := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (by omega : 1 < M.card)
  obtain ⟨hp1, hp2, hp1n, hp2n, hpd⟩ := hM p hp
  obtain ⟨hq1, hq2, hq1n, hq2n, hqd⟩ := hM q hq
  have hR8 : (extremePoints ℝ (R : Set E)).ncard + 2 = 2 * 4 := by omega
  have hX8 : (extremePoints ℝ X).ncard = 2 * 4 := by omega
  -- restrict both pairs to `R`
  obtain ⟨-, -, T, T', hT, hT', hTr, hT'r, hTn, hT'n, hTd⟩ :=
    hX.exists_complementary_restriction (by norm_num) h4 hX8 hR hR8 hp1 hp1n hp2 hp2n hpd
  obtain ⟨-, -, U, U', hU, hU', hUr, hU'r, hUn, hU'n, hUd⟩ :=
    hX.exists_complementary_restriction (by norm_num) h4 hX8 hR hR8 hq1 hq1n hq2 hq2n hqd
  -- the restrictions differ
  have hne : s((T : Set E), (T' : Set E)) ≠ s((U : Set E), (U' : Set E)) := by
    intro h
    rw [hT, hT', hU, hU'] at h
    have := hX.sym2_eq_of_complementary_of_inter_eq (by norm_num) h4 hX8 hR hR8 ⟨hp1, hp1n⟩
      ⟨hp2, hp2n⟩ ⟨hq1, hq1n⟩ ⟨hq2, hq2n⟩ hpd hqd h
    rcases Sym2.eq_iff.1 this with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact hpq (Prod.ext h1 h2)
    · exact (hMM p hp q hq hpq).2.1 h1
  have hRp : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  have h3 : finrank ℝ (vectorSpan ℝ (R : Set E)) = 3 :=
    R.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hR
  have h11 := hRp.eleven_le_natCard_edges_of_complementary_triangles h3 hR6
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hTd hUd hne
  have heu := hRp.euler_three h3
  have h1 := hRp.fv_one_eq_ncard_extremePoints
  simp only [fv] at h1
  omega

end KalaiD5
