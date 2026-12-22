/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.RidgeMoments

/-!
# Facets omitting two vertices

Let `X` be a polytope of dimension `4` with `n ≥ 7` vertices. A facet (a face of rank `4`) with
exactly `n - 2` vertices omits a two-element set of vertices of `X`, its *omitted pair*;
`omittedPairs X` is the set of these pairs. Vertex sets are sets of extreme points.

* (a) `PolytopeSet.ncard_omittedPairs`: a facet is determined by its omitted pair, so there are as
  many omitted pairs as facets with `n - 2` vertices.
  `PolytopeSet.subset_and_ncard_of_mem_omittedPairs`: an omitted pair is a two-element set of
  vertices. `PolytopeSet.inter_eq_empty_of_mem_omittedPairs`: no omitted pair meets two others.
* (b) `PolytopeSet.three_mul_ncard_omittedPairs_le`: `3 |𝒟| ≤ 2 n`.
* (d) `PolytopeSet.ncard_omittedPairs_eq_of_seven`: at `n = 7`, if every facet has at most five
  vertices, then `|𝒟| = 4 - (e - v - g)`; and
  `PolytopeSet.vertexSurplus_add_toricG2_le_facetSurplus_of_seven`: `e - v - g ≥ 0`.
* (e) `PolytopeSet.exists_labels_of_ncard_omittedPairs_eq_four`: at `n = 7` with four omitted
  pairs, the omitted-pair graph is `P₃ ⊔ K₂ ⊔ K₂` or `P₃ ⊔ P₃ ⊔ K₁`, with labelled vertices.

Part (c) (`n ≤ 8` when there are at least three omitted pairs) is in
`LocalGeometry/OmittedPairsEight.lean`.

The geometric input is `PolytopeSet.ncard_extremePoints_inter_inter_le_two`: three distinct facets
of a four-polytope have at most two common vertices, as their intersection is neither a facet nor a
`2`-face (a `2`-face lies in exactly two facets). If `D₁` meets `D₂` and `D₃`, the three facets
share at least `n - 4 ≥ 3` vertices. This uses the triple intersection directly, in place of
polygons `G₁ ∩ G₂`, `G₁ ∩ G₃` and a fact (H1). Parts (b) and (e) are then finite
combinatorics (section `Combinatorics`, by weighted double counting of incidences), and (d)
evaluates `finsum_ncard_extremePoints_ridges` under the cap.
-/

@[expose] public section

open Set Module

namespace KalaiD5

/-! ### Finite combinatorics of omitted pairs -/

section Combinatorics

variable {α : Type*} {V : Set α} {O : Set (Set α)}

/-- A two-element set containing `c` is `{a, c}` for some `a ≠ c`. -/
private theorem exists_eq_pair_of_mem {D : Set α} {c : α} (hD : D.ncard = 2) (hc : c ∈ D) :
    ∃ a, a ≠ c ∧ D = {a, c} := by
  obtain ⟨x, y, hxy, rfl⟩ := ncard_eq_two.1 hD
  rcases (by simpa using hc : c = x ∨ c = y) with rfl | rfl
  · exact ⟨y, hxy.symm, pair_comm _ _⟩
  · exact ⟨x, hxy, rfl⟩

/-- A list without duplicates, with entries in a finite set `V` and at least `|V|` entries,
enumerates `V`. -/
private theorem eq_setOf_mem_of_nodup (hV : V.Finite) {l : List α} (hl : l.Nodup)
    (hlV : ∀ x ∈ l, x ∈ V) (hlen : V.ncard ≤ l.length) : V = {x | x ∈ l} := by
  classical
  refine (eq_of_subset_of_ncard_le (s := {x | x ∈ l}) hlV ?_ hV).symm
  rwa [← List.coe_toFinset, ncard_coe_finset, List.toFinset_card_of_nodup hl]

/-- A family of two-element subsets of a finite set is finite. -/
private theorem finite_of_forall_subset (hV : V.Finite) (hO : ∀ D ∈ O, D ⊆ V ∧ D.ncard = 2) :
    O.Finite :=
  hV.finite_subsets.subset fun D hD ↦ (hO D hD).1

/-- **Weighted double counting** of incidences between the points of a finite set `V` and a
family `O` of two-element subsets of `V`, with `deg v = |{D ∈ O | v ∈ D}|`: if the weights of the
two points of each member add up to at least `m`, and `deg v * w v ≤ k` at every point, then
`m |O| ≤ k |V|`. -/
private theorem mul_ncard_le_of_weight (hV : V.Finite) (hO : ∀ D ∈ O, D ⊆ V ∧ D.ncard = 2)
    (w : α → ℤ) (m k : ℤ) (hm : ∀ x y, x ≠ y → ({x, y} : Set α) ∈ O → m ≤ w x + w y)
    (hk : ∀ v, ({D ∈ O | v ∈ D}.ncard : ℤ) * w v ≤ k) :
    m * O.ncard ≤ k * V.ncard := by
  classical
  have hOf := finite_of_forall_subset hV hO
  have h1 := Finset.card_nsmul_le_sum hOf.toFinset
    (fun D ↦ ∑ v ∈ hV.toFinset, if v ∈ D then w v else 0) m fun D hD ↦ by
      rw [Finite.mem_toFinset] at hD
      obtain ⟨x, y, hxy, hDxy⟩ := ncard_eq_two.1 (hO D hD).2
      have hfil : hV.toFinset.filter (· ∈ D) = {x, y} := by
        ext v
        simp only [Finset.mem_filter, Finite.mem_toFinset, Finset.mem_insert,
          Finset.mem_singleton]
        exact ⟨fun h ↦ by simpa [hDxy] using h.2,
          fun h ↦ ⟨(hO D hD).1 (by simpa [hDxy] using h), by simpa [hDxy] using h⟩⟩
      rw [← Finset.sum_filter, hfil, Finset.sum_pair hxy]
      exact hm x y hxy (hDxy ▸ hD)
  have h2 := Finset.sum_le_card_nsmul hV.toFinset
    (fun v ↦ ({D ∈ O | v ∈ D}.ncard : ℤ) * w v) k fun v _ ↦ hk v
  have hsum : ∑ D ∈ hOf.toFinset, ∑ v ∈ hV.toFinset, (if v ∈ D then w v else 0) =
      ∑ v ∈ hV.toFinset, ({D ∈ O | v ∈ D}.ncard : ℤ) * w v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hdeg : (↑(hOf.toFinset.filter (v ∈ ·)) : Set (Set α)) = {D ∈ O | v ∈ D} := by
      ext D
      simp
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← ncard_coe_finset, hdeg]
  rw [ncard_eq_toFinset_card O hOf, ncard_eq_toFinset_card V hV]
  simp only [nsmul_eq_mul] at h1 h2
  linarith

/-- In a family of sets in which no member meets two others, every point lies in at most two
members. -/
private theorem ncard_sep_mem_le_two (hOf : O.Finite)
    (hP : ∀ D₁ ∈ O, ∀ D₂ ∈ O, ∀ D₃ ∈ O, D₁ ≠ D₂ → D₁ ≠ D₃ → D₂ ≠ D₃ →
      (D₁ ∩ D₂).Nonempty → D₁ ∩ D₃ = ∅) (v : α) :
    {D ∈ O | v ∈ D}.ncard ≤ 2 := by
  by_contra h
  obtain ⟨A, B, C, hA, hB, hC, hAB, hAC, hBC⟩ :=
    (two_lt_ncard_iff (hOf.subset (sep_subset _ _))).1 (not_le.1 h)
  have h0 := hP A hA.1 B hB.1 C hC.1 hAB hAC hBC ⟨v, hA.2, hB.2⟩
  exact (eq_empty_iff_forall_notMem.1 h0) v ⟨hA.2, hC.2⟩

/-- In a family of two-element sets in which no member meets two others, the two points of a
member do not both lie in two members. -/
private theorem ncard_sep_add_ncard_sep_le_three (hOf : O.Finite) (hO2 : ∀ D ∈ O, D.ncard = 2)
    (hP : ∀ D₁ ∈ O, ∀ D₂ ∈ O, ∀ D₃ ∈ O, D₁ ≠ D₂ → D₁ ≠ D₃ → D₂ ≠ D₃ →
      (D₁ ∩ D₂).Nonempty → D₁ ∩ D₃ = ∅) {x y : α} (hxy : x ≠ y) (hD : ({x, y} : Set α) ∈ O) :
    {D ∈ O | x ∈ D}.ncard + {D ∈ O | y ∈ D}.ncard ≤ 3 := by
  have hx2 := ncard_sep_mem_le_two hOf hP x
  have hy2 := ncard_sep_mem_le_two hOf hP y
  by_contra h
  obtain ⟨D', hD', hne'⟩ := exists_ne_of_one_lt_ncard (s := {D ∈ O | x ∈ D}) (by omega) {x, y}
  obtain ⟨D'', hD'', hne''⟩ := exists_ne_of_one_lt_ncard (s := {D ∈ O | y ∈ D}) (by omega) {x, y}
  by_cases h' : D' = D''
  · subst h'
    have h2 := hO2 _ hD'.1
    exact hne' (eq_of_subset_of_ncard_le (insert_subset hD'.2 (singleton_subset_iff.2 hD''.2))
      (by rw [h2, ncard_pair hxy]) (finite_of_ncard_ne_zero (by rw [h2]; norm_num))).symm
  · exact (eq_empty_iff_forall_notMem.1 (hP {x, y} hD D' hD'.1 D'' hD''.1 (Ne.symm hne')
      (Ne.symm hne'') h' ⟨x, by simp, hD'.2⟩)) y ⟨by simp, hD''.2⟩

/-- **Part (b), combinatorial form**: a family of two-element subsets of a
finite set `V` in which no member meets two others has at most `2 |V| / 3` members. With the weight
`3 - deg`, a point of degree `0`, `1` or `2` carries `deg (3 - deg) ≤ 2`, and each member carries at
least `3`, as the degrees of its two points add up to at most `3`. -/
private theorem three_mul_ncard_le (hV : V.Finite) (hO : ∀ D ∈ O, D ⊆ V ∧ D.ncard = 2)
    (hP : ∀ D₁ ∈ O, ∀ D₂ ∈ O, ∀ D₃ ∈ O, D₁ ≠ D₂ → D₁ ≠ D₃ → D₂ ≠ D₃ →
      (D₁ ∩ D₂).Nonempty → D₁ ∩ D₃ = ∅) :
    3 * O.ncard ≤ 2 * V.ncard := by
  have hOf := finite_of_forall_subset hV hO
  have := mul_ncard_le_of_weight hV hO (fun v ↦ 3 - ({D ∈ O | v ∈ D}.ncard : ℤ)) 3 2
    (fun x y hxy hD ↦ by
      have := ncard_sep_add_ncard_sep_le_three hOf (fun D hD ↦ (hO D hD).2) hP hxy hD
      omega)
    fun v ↦ by
      have h2 := ncard_sep_mem_le_two hOf hP v
      generalize {D ∈ O | v ∈ D}.ncard = d at h2 ⊢
      interval_cases d <;> norm_num
  omega

/-- A family of pairwise disjoint two-element subsets of a finite set `V` has at most `|V| / 2`
members (double counting with the weight `1`). -/
private theorem two_mul_ncard_le_of_pairwise (hV : V.Finite) (hO : ∀ D ∈ O, D ⊆ V ∧ D.ncard = 2)
    (hdisj : ∀ D₁ ∈ O, ∀ D₂ ∈ O, D₁ ≠ D₂ → D₁ ∩ D₂ = ∅) :
    2 * O.ncard ≤ V.ncard := by
  have hOf := finite_of_forall_subset hV hO
  have := mul_ncard_le_of_weight hV hO (fun _ ↦ 1) 2 1 (fun _ _ _ _ ↦ by norm_num) fun v ↦ by
    rw [mul_one, Nat.cast_le_one]
    by_contra h
    obtain ⟨A, B, hA, hB, hAB⟩ :=
      (one_lt_ncard_iff (hOf.subset (sep_subset _ _))).1 (not_le.1 h)
    exact (eq_empty_iff_forall_notMem.1 (hdisj A hA.1 B hB.1 hAB)) v ⟨hA.2, hB.2⟩
  omega

/-- **Part (e), combinatorial form**: four two-element subsets of a
seven-element set `V`, no one meeting two others, are `{ac, bc, d₁d₂, d₃d₄}` or
`{ac, bc, d₁d₃, d₂d₃}` for a labelling `a, b, c, d₁, …, d₄` of `V`. -/
private theorem exists_labels_of_ncard_eq_four (hV : V.Finite) (h7 : V.ncard = 7)
    (hO : ∀ D ∈ O, D ⊆ V ∧ D.ncard = 2)
    (hP : ∀ D₁ ∈ O, ∀ D₂ ∈ O, ∀ D₃ ∈ O, D₁ ≠ D₂ → D₁ ≠ D₃ → D₂ ≠ D₃ →
      (D₁ ∩ D₂).Nonempty → D₁ ∩ D₃ = ∅) (hN : O.ncard = 4) :
    ∃ a b c d₁ d₂ d₃ d₄ : α, [a, b, c, d₁, d₂, d₃, d₄].Nodup ∧ V = {a, b, c, d₁, d₂, d₃, d₄} ∧
      (O = {{a, c}, {b, c}, {d₁, d₂}, {d₃, d₄}} ∨ O = {{a, c}, {b, c}, {d₁, d₃}, {d₂, d₃}}) := by
  -- Two members meet: four pairwise disjoint pairs would need eight points.
  obtain ⟨D₁, hD₁, D₂, hD₂, h12, c, hc₁, hc₂⟩ :
      ∃ D₁ ∈ O, ∃ D₂ ∈ O, D₁ ≠ D₂ ∧ (D₁ ∩ D₂).Nonempty := by
    by_contra h
    push Not at h
    have := two_mul_ncard_le_of_pairwise hV hO h
    omega
  obtain ⟨a, hac, rfl⟩ := exists_eq_pair_of_mem (hO _ hD₁).2 hc₁
  obtain ⟨b, hbc, rfl⟩ := exists_eq_pair_of_mem (hO _ hD₂).2 hc₂
  have hab : a ≠ b := by rintro rfl; exact h12 rfl
  have hmV : ∀ D ∈ O, ∀ x ∈ D, x ∈ V := fun D hD x hx ↦ (hO D hD).1 hx
  have hV₁ := hmV _ hD₁
  have hV₂ := hmV _ hD₂
  -- The two other members, both disjoint from `{a, c}` and `{b, c}`.
  have hsub : ({{a, c}, {b, c}} : Set (Set α)) ⊆ O :=
    insert_subset hD₁ (singleton_subset_iff.2 hD₂)
  obtain ⟨D₃, D₄, h34, hrest⟩ : ∃ D₃ D₄, D₃ ≠ D₄ ∧ O \ {{a, c}, {b, c}} = {D₃, D₄} := by
    refine ncard_eq_two.1 ?_
    rw [ncard_sdiff hsub, hN, ncard_pair h12]
  have hOeq : O = {{a, c}, {b, c}, D₃, D₄} := by
    conv_lhs => rw [← union_sdiff_cancel hsub, hrest]
    rw [insert_union, singleton_union]
  have hD₃ : D₃ ∈ O \ {{a, c}, {b, c}} := by rw [hrest]; exact mem_insert _ _
  have hD₄ : D₄ ∈ O \ {{a, c}, {b, c}} := by rw [hrest]; exact mem_insert_of_mem _ rfl
  simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or] at hD₃ hD₄
  have hm : ({a, c} ∩ {b, c} : Set α).Nonempty := ⟨c, by simp⟩
  have hm' : ({b, c} ∩ {a, c} : Set α).Nonempty := ⟨c, by simp⟩
  have e13 := hP _ hD₁ _ hD₂ _ hD₃.1 h12 (Ne.symm hD₃.2.1) (Ne.symm hD₃.2.2) hm
  have e14 := hP _ hD₁ _ hD₂ _ hD₄.1 h12 (Ne.symm hD₄.2.1) (Ne.symm hD₄.2.2) hm
  have e23 := hP _ hD₂ _ hD₁ _ hD₃.1 (Ne.symm h12) (Ne.symm hD₃.2.2) (Ne.symm hD₃.2.1) hm'
  have e24 := hP _ hD₂ _ hD₁ _ hD₄.1 (Ne.symm h12) (Ne.symm hD₄.2.2) (Ne.symm hD₄.2.1) hm'
  have hV₃ := hmV _ hD₃.1
  have hV₄ := hmV _ hD₄.1
  rw [← disjoint_iff_inter_eq_empty] at e13 e14 e23 e24
  -- Seven distinct points of `V` enumerate it.
  suffices H : ∃ d₁ d₂ d₃ d₄, [a, b, c, d₁, d₂, d₃, d₄].Nodup ∧
      (∀ x ∈ [a, b, c, d₁, d₂, d₃, d₄], x ∈ V) ∧
      (O = {{a, c}, {b, c}, {d₁, d₂}, {d₃, d₄}} ∨ O = {{a, c}, {b, c}, {d₁, d₃}, {d₂, d₃}}) by
    obtain ⟨d₁, d₂, d₃, d₄, hnd, hlV, hO'⟩ := H
    refine ⟨a, b, c, d₁, d₂, d₃, d₄, hnd, ?_, hO'⟩
    rw [eq_setOf_mem_of_nodup hV hnd hlV h7.le]
    ext x
    simp
  simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq] at hV₁ hV₂
  rcases (D₃ ∩ D₄).eq_empty_or_nonempty with h34' | ⟨d₃, hd₃, hd₃'⟩
  · -- `D₃` and `D₄` are disjoint: `Γ = P₃ ⊔ K₂ ⊔ K₂`.
    obtain ⟨d₁, d₂, hd12, rfl⟩ := ncard_eq_two.1 (hO _ hD₃.1).2
    obtain ⟨d₃, d₄, hd34, rfl⟩ := ncard_eq_two.1 (hO _ hD₄.1).2
    rw [← disjoint_iff_inter_eq_empty] at h34'
    simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert_iff, mem_singleton_iff,
      not_or] at e13 e14 e23 e24 h34'
    simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq] at hV₃ hV₄
    refine ⟨d₁, d₂, d₃, d₄, ?_, ?_, Or.inl hOeq⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
        not_or]
      grind
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [hV₁.1, hV₂.1, hV₁.2, hV₃.1, hV₃.2, hV₄.1, hV₄.2]
  · -- `D₃` and `D₄` meet at `d₃`: `Γ = P₃ ⊔ P₃ ⊔ K₁`, and `d₄` is the seventh point.
    obtain ⟨d₁, hd13, rfl⟩ := exists_eq_pair_of_mem (hO _ hD₃.1).2 hd₃
    obtain ⟨d₂, hd23, rfl⟩ := exists_eq_pair_of_mem (hO _ hD₄.1).2 hd₃'
    have hd12 : d₁ ≠ d₂ := by rintro rfl; exact h34 rfl
    simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert_iff, mem_singleton_iff,
      not_or] at e13 e14 e23 e24
    simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq] at hV₃ hV₄
    obtain ⟨d₄, hd₄V, hd₄⟩ : ∃ d₄ ∈ V, d₄ ∉ {x | x ∈ [a, b, c, d₁, d₂, d₃]} := by
      by_contra h
      push Not at h
      classical
      have h6 : {x | x ∈ [a, b, c, d₁, d₂, d₃]}.ncard ≤ 6 := by
        rw [← List.coe_toFinset, ncard_coe_finset]
        exact List.toFinset_card_le _
      have := ncard_le_ncard h (List.finite_toSet _)
      omega
    simp only [mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd₄
    refine ⟨d₁, d₂, d₃, d₄, ?_, ?_, Or.inr hOeq⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
        not_or]
      grind
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [hV₁.1, hV₂.1, hV₁.2, hV₃.1, hV₄.1, hV₃.2, hd₄V]

end Combinatorics

/-! ### Omitted pairs of a four-polytope -/

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- **The omitted pairs** of `X`: the sets `V(X) \ V(G)`, where `V(·)`
is the set of extreme points, over the faces `G` of rank `4` of `X` with exactly two extreme points
fewer than `X`. The intended reading needs `X` to be a polytope of dimension `4`: then the faces of
rank `4` are its facets, and these are the pairs of vertices omitted by the facets with
`f₀(X) - 2` vertices, the edges of the omitted-pair graph `Γ`. -/
def omittedPairs (X : Set E) : Set (Set E) :=
  {D | ∃ G : Face X, G.rank = 4 ∧
    (extremePoints ℝ (G : Set E)).ncard + 2 = (extremePoints ℝ X).ncard ∧
    D = extremePoints ℝ X \ extremePoints ℝ (G : Set E)}

namespace PolytopeSet

/-- The extreme points of a face of `X` are extreme points of `X`. -/
private theorem extremePoints_face_subset (G : Face X) :
    extremePoints ℝ (G : Set E) ⊆ extremePoints ℝ X :=
  G.isFaceOf.isExtreme.extremePoints_subset_extremePoints

/-- A face of rank at most `2` of a polytope has at most two extreme points
(the counting-in-faces lemma (b), (d)). -/
private theorem ncard_extremePoints_le_two (hX : PolytopeSet X) (K : Face X) (hK : K.rank ≤ 2) :
    (extremePoints ℝ (K : Set E)).ncard ≤ 2 := by
  rcases (show K.rank = 0 ∨ K.rank = 1 ∨ K.rank = 2 by omega) with h | h | h
  · rw [(Face.rank_eq_zero_iff K).1 h, extremePoints_empty, ncard_empty]
    omega
  · obtain ⟨v, -, hv⟩ := (Face.rank_eq_one_iff hX K).1 h
    rw [hv, extremePoints_singleton, ncard_singleton]
    omega
  · obtain ⟨v, -, w, -, -, hvw⟩ := (Face.rank_eq_two_iff hX K).1 h
    rw [hvw, extremePoints_segment]
    exact (ncard_insert_le _ _).trans (by rw [ncard_singleton])

/-- Two faces of a polytope, one below the other, with the same rank are equal. -/
private theorem eq_of_le_of_rank_eq (hX : PolytopeSet X) {A B : Face X} (hAB : A ≤ B)
    (h : A.rank = B.rank) : A = B := by
  by_contra hne
  exact absurd h (Face.rank_strictMono hX (lt_of_le_of_ne hAB hne)).ne

/-- **Three facets of a four-polytope have at most two common vertices.** For three distinct faces
`G₁, G₂, G₃` of rank `4` of a polytope `X` of dimension `4`, the face `G₁ ∩ G₂ ∩ G₃` has rank at
most `2`: it is not `G₁` (else `G₁ ≤ G₂`, and equal ranks give `G₁ = G₂`), and it is not a `2`-face,
since a face of rank `3` lies in exactly two faces of rank `4` (`natCard_facets_ge_ridge`). So it
has at most two extreme points, and its extreme points are the common
extreme points of the `Gᵢ` (`IsFaceOf.extremePoints_inter`). -/
theorem ncard_extremePoints_inter_inter_le_two (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {G₁ G₂ G₃ : Face X} (hG₁ : G₁.rank = 4)
    (hG₂ : G₂.rank = 4) (hG₃ : G₃.rank = 4) (h12 : G₁ ≠ G₂) (h13 : G₁ ≠ G₃) (h23 : G₂ ≠ G₃) :
    (extremePoints ℝ (G₁ : Set E) ∩ extremePoints ℝ (G₂ : Set E) ∩
      extremePoints ℝ (G₃ : Set E)).ncard ≤ 2 := by
  let K : Face X := ⟨(G₁ : Set E) ∩ G₂ ∩ G₃, (G₁.isFaceOf.inter G₂.isFaceOf).inter G₃.isFaceOf⟩
  have hK₁ : K ≤ G₁ := fun _ hx ↦ hx.1.1
  have hK₂ : K ≤ G₂ := fun _ hx ↦ hx.1.2
  have hK₃ : K ≤ G₃ := fun _ hx ↦ hx.2
  have hV : extremePoints ℝ (K : Set E) = extremePoints ℝ (G₁ : Set E) ∩
      extremePoints ℝ (G₂ : Set E) ∩ extremePoints ℝ (G₃ : Set E) := by
    change extremePoints ℝ (G₁.carrier ∩ G₂.carrier ∩ G₃.carrier) =
      extremePoints ℝ G₁.carrier ∩ extremePoints ℝ G₂.carrier ∩ extremePoints ℝ G₃.carrier
    rw [(G₁.isFaceOf.inter G₂.isFaceOf).extremePoints_inter G₃.isFaceOf,
      G₁.isFaceOf.extremePoints_inter G₂.isFaceOf]
  rw [← hV]
  refine ncard_extremePoints_le_two hX K ?_
  have hle : K.rank ≤ G₁.rank := (Face.rank_strictMono hX).monotone hK₁
  have hne4 : K.rank ≠ 4 := fun h ↦ h12 <| by
    have hKG : K = G₁ := eq_of_le_of_rank_eq hX hK₁ (h.trans hG₁.symm)
    exact eq_of_le_of_rank_eq hX (hKG ▸ hK₂) (hG₁.trans hG₂.symm)
  have hne3 : K.rank ≠ 3 := fun h ↦ by
    have hc := hX.natCard_facets_ge_ridge (k := 2) h4 K h
    have := hX.finite_face
    have hsub : ({G₁, G₂, G₃} : Set (Face X)) ⊆ {F | K ≤ F ∧ F.rank = 2 + 2} := by
      rintro F (rfl | rfl | rfl)
      exacts [⟨hK₁, hG₁⟩, ⟨hK₂, hG₂⟩, ⟨hK₃, hG₃⟩]
    have h3 := ncard_le_ncard hsub (toFinite _)
    rw [ncard_eq_three.2 ⟨G₁, G₂, G₃, h12, h13, h23, rfl⟩, ← Nat.card_coe_set_eq] at h3
    change 3 ≤ Nat.card {F : Face X // K ≤ F ∧ F.rank = 2 + 2} at h3
    omega
  omega

/-- The omitted pair of a facet with `n - 2` vertices has two elements. -/
private theorem ncard_diff_extremePoints (hX : PolytopeSet X) (G : Face X)
    (hG : (extremePoints ℝ (G : Set E)).ncard + 2 = (extremePoints ℝ X).ncard) :
    (extremePoints ℝ X \ extremePoints ℝ (G : Set E)).ncard = 2 := by
  rw [ncard_sdiff (extremePoints_face_subset G) (G.isFaceOf.polytopeSet hX).extremePoints_finite]
  omega

/-- **Part (a), first clause**: a facet with `n - 2` vertices is determined by
its omitted pair, so the omitted pairs of `X` are as many as the faces of rank `4` with two extreme
points fewer than `X`. A face is the convex hull of its extreme points
(`PolytopeSet.eq_of_extremePoints_eq`), and these are `V(X) \ D_G`. The hypotheses `h4` and `h7`
are not used; they are those of the other clauses of (a). -/
theorem ncard_omittedPairs [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (_h4 : finrank ℝ (vectorSpan ℝ X) = 4) (_h7 : 7 ≤ (extremePoints ℝ X).ncard) :
    (omittedPairs X).ncard = Nat.card {G : Face X // G.rank = 4 ∧
      (extremePoints ℝ (G : Set E)).ncard + 2 = (extremePoints ℝ X).ncard} := by
  let f : {G : Face X // G.rank = 4 ∧
      (extremePoints ℝ (G : Set E)).ncard + 2 = (extremePoints ℝ X).ncard} → Set E :=
    fun G ↦ extremePoints ℝ X \ extremePoints ℝ ((G : Face X) : Set E)
  have hrange : omittedPairs X = range f := by
    ext D
    exact ⟨fun ⟨G, hG, hGn, h⟩ ↦ ⟨⟨G, hG, hGn⟩, h.symm⟩,
      fun ⟨⟨G, hG, hGn⟩, h⟩ ↦ ⟨G, hG, hGn, h.symm⟩⟩
  rw [hrange, ncard_range_of_injective]
  rintro ⟨G, hG⟩ ⟨G', hG'⟩ h
  have hV : extremePoints ℝ (G : Set E) = extremePoints ℝ (G' : Set E) := by
    rw [← sdiff_sdiff_cancel_left (extremePoints_face_subset G),
      ← sdiff_sdiff_cancel_left (extremePoints_face_subset G')]
    exact congrArg _ h
  exact Subtype.ext (SetLike.coe_injective
    ((G.isFaceOf.polytopeSet hX).eq_of_extremePoints_eq (G'.isFaceOf.polytopeSet hX) hV))

/-- **Part (a), second clause**: an omitted pair is a two-element set of
vertices of `X`. The hypotheses `h4` and `h7` are not used; they are those of the other clauses of
(a). -/
theorem subset_and_ncard_of_mem_omittedPairs [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (_h4 : finrank ℝ (vectorSpan ℝ X) = 4) (_h7 : 7 ≤ (extremePoints ℝ X).ncard) {D : Set E}
    (hD : D ∈ omittedPairs X) : D ⊆ extremePoints ℝ X ∧ D.ncard = 2 := by
  obtain ⟨G, -, hG, rfl⟩ := hD
  exact ⟨sdiff_subset, ncard_diff_extremePoints hX G hG⟩

/-- **Part (a), third clause**: no omitted pair meets two others. If `D₁`
meets `D₂` and `D₃`, then `|D₁ ∪ D₂ ∪ D₃| ≤ 4`, so the three facets share at least
`n - 4 ≥ 3` vertices, against `ncard_extremePoints_inter_inter_le_two`. -/
theorem inter_eq_empty_of_mem_omittedPairs [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h7 : 7 ≤ (extremePoints ℝ X).ncard) {D1 D2 D3 : Set E}
    (h1 : D1 ∈ omittedPairs X) (h2 : D2 ∈ omittedPairs X) (h3 : D3 ∈ omittedPairs X)
    (h12 : D1 ≠ D2) (h13 : D1 ≠ D3) (h23 : D2 ≠ D3) (hm : (D1 ∩ D2).Nonempty) :
    D1 ∩ D3 = ∅ := by
  obtain ⟨G₁, hG₁, hn₁, rfl⟩ := h1
  obtain ⟨G₂, hG₂, hn₂, rfl⟩ := h2
  obtain ⟨G₃, hG₃, hn₃, rfl⟩ := h3
  have hne : ∀ {G G' : Face X}, extremePoints ℝ X \ extremePoints ℝ (G : Set E) ≠
      extremePoints ℝ X \ extremePoints ℝ (G' : Set E) → G ≠ G' := fun h e ↦ h (e ▸ rfl)
  have hle := hX.ncard_extremePoints_inter_inter_le_two h4 hG₁ hG₂ hG₃ (hne h12) (hne h13)
    (hne h23)
  by_contra h0
  obtain ⟨x, hx₁, hx₂⟩ := hm
  obtain ⟨y, hy₁, hy₃⟩ := nonempty_iff_ne_empty.2 h0
  set V := extremePoints ℝ X
  set A := V \ extremePoints ℝ (G₁ : Set E)
  set B := (V \ extremePoints ℝ (G₂ : Set E)) \ {x} with hB
  set C := (V \ extremePoints ℝ (G₃ : Set E)) \ {y} with hC
  set T := extremePoints ℝ (G₁ : Set E) ∩ extremePoints ℝ (G₂ : Set E) ∩
    extremePoints ℝ (G₃ : Set E)
  -- Every vertex is omitted by `G₁`, or by `G₂` (and is not `x`), or by `G₃` (and is not `y`), or
  -- is common to the three facets.
  have hcover : V ⊆ A ∪ B ∪ C ∪ T := fun v hv ↦ by
    by_cases a₁ : v ∈ extremePoints ℝ (G₁ : Set E)
    · by_cases a₂ : v ∈ extremePoints ℝ (G₂ : Set E)
      · by_cases a₃ : v ∈ extremePoints ℝ (G₃ : Set E)
        · exact Or.inr ⟨⟨a₁, a₂⟩, a₃⟩
        · exact Or.inl (Or.inr ⟨⟨hv, a₃⟩, fun e ↦ hy₁.2 (e ▸ a₁)⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨⟨hv, a₂⟩, fun e ↦ hx₁.2 (e ▸ a₁)⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨hv, a₁⟩))
  have hUV : A ∪ B ∪ C ∪ T ⊆ V :=
    union_subset (union_subset (union_subset sdiff_subset (sdiff_subset.trans sdiff_subset))
      (sdiff_subset.trans sdiff_subset))
      (inter_subset_left.trans (inter_subset_left.trans (extremePoints_face_subset G₁)))
  have hc := ncard_le_ncard hcover (hX.extremePoints_finite.subset hUV)
  have hu₁ := ncard_union_le (A ∪ B ∪ C) T
  have hu₂ := ncard_union_le (A ∪ B) C
  have hu₃ := ncard_union_le A B
  have hd₁ : A.ncard = 2 := ncard_diff_extremePoints hX G₁ hn₁
  have hd₂ : B.ncard = 1 := by
    rw [hB, ncard_sdiff_singleton_of_mem hx₂, ncard_diff_extremePoints hX G₂ hn₂]
  have hd₃ : C.ncard = 1 := by
    rw [hC, ncard_sdiff_singleton_of_mem hy₃, ncard_diff_extremePoints hX G₃ hn₃]
  omega

/-- **Part (b)**: `3 |𝒟| ≤ 2 n`, that is `|𝒢| ≤ ⌊2n/3⌋`. Every omitted pair
is a two-element set of vertices and none meets two others (a); the bound is the double count of
incidences between vertices and omitted pairs. -/
theorem three_mul_ncard_omittedPairs_le [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h7 : 7 ≤ (extremePoints ℝ X).ncard) :
    3 * (omittedPairs X).ncard ≤ 2 * (extremePoints ℝ X).ncard :=
  three_mul_ncard_le hX.extremePoints_finite
    (fun _ hD ↦ hX.subset_and_ncard_of_mem_omittedPairs h4 h7 hD)
    fun _ h₁ _ h₂ _ h₃ h12 h13 h23 hm ↦
      hX.inter_eq_empty_of_mem_omittedPairs h4 h7 h₁ h₂ h₃ h12 h13 h23 hm

/-- At `n = 7` under the cap, a facet `R` has `f₀(R) - 4 = 1` if it has five vertices and `0`
otherwise, so `∑ (f₀(R) - 4)` over the facets is the number of facets with five vertices. -/
private theorem finsum_ncard_extremePoints_ridges_eq_of_seven (hX : PolytopeSet X)
    (h7 : (extremePoints ℝ X).ncard = 7)
    (hcap : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard ≤ 5) :
    ∑ᶠ R : {R : Face X // R.rank = 4}, (((extremePoints ℝ ((R : Face X) : Set E)).ncard : ℤ) - 4) =
      Nat.card {G : Face X // G.rank = 4 ∧
        (extremePoints ℝ (G : Set E)).ncard + 2 = (extremePoints ℝ X).ncard} := by
  classical
  have := hX.finite_face
  have : Fintype {R : Face X // R.rank = 4} := Fintype.ofFinite _
  have hterm : ∀ R : {R : Face X // R.rank = 4},
      (((extremePoints ℝ ((R : Face X) : Set E)).ncard : ℤ) - 4) =
        if (extremePoints ℝ ((R : Face X) : Set E)).ncard + 2 = (extremePoints ℝ X).ncard
        then 1 else 0 := by
    rintro ⟨R, hR⟩
    have hne : (R : Set E).Nonempty := by
      rw [nonempty_iff_ne_empty, Ne, ← Face.rank_eq_zero_iff, hR]
      omega
    have hdim := Face.rank_eq_finrank_vectorSpan_add_one R hne
    have hlow : finrank ℝ (vectorSpan ℝ (R : Set E)) + 1 ≤ (extremePoints ℝ (R : Set E)).ncard :=
      (R.isFaceOf.polytopeSet hX).finrank_vectorSpan_add_one_le_ncard hne
    have hup := hcap R hR
    dsimp only
    split_ifs with h <;> omega
  rw [finsum_congr hterm, finsum_eq_sum_of_fintype, Finset.sum_boole, Nat.cast_inj,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun R : Face X ↦ R.rank = 4)
    fun R ↦ (extremePoints ℝ (R : Set E)).ncard + 2 = (extremePoints ℝ X).ncard)

/-- **Part (d)**, five facet gap: for a four-polytope with seven vertices
whose facets have at most five vertices, the number `N₅ = |𝒢|` of facets with five vertices is
`4 - (e - v - g)`. Under the cap, `∑ (f₀(R) - 4)` over the facets `R` is `N₅`; it is
`4v - 4e + u + z` (`finsum_ncard_extremePoints_ridges`), and `u + z = g - v + 3e`
(`toricG2_eq_of_finrank_eq_four`), with `v = 2`. -/
theorem ncard_omittedPairs_eq_of_seven [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h7 : (extremePoints ℝ X).ncard = 7)
    (hcap : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard ≤ 5) :
    ((omittedPairs X).ncard : ℤ) = 4 - (facetSurplus X - vertexSurplus X - toricG2 X) := by
  have hsum := hX.finsum_ncard_extremePoints_ridges h4
  have htor := hX.toricG2_eq_of_finrank_eq_four h4
  rw [finsum_ncard_extremePoints_ridges_eq_of_seven hX h7 hcap,
    ← hX.ncard_omittedPairs h4 (by omega)] at hsum
  have hv : vertexSurplus X = 2 := by
    rw [vertexSurplus, h7]
    norm_num
  linarith

/-- **Part (d)**, the gap: for a four-polytope with seven vertices whose facets
have at most five vertices, `e - v - g ≥ 0`, since `N₅ ≤ ⌊14/3⌋ = 4` by (b). -/
theorem vertexSurplus_add_toricG2_le_facetSurplus_of_seven [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h7 : (extremePoints ℝ X).ncard = 7)
    (hcap : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard ≤ 5) :
    vertexSurplus X + toricG2 X ≤ facetSurplus X := by
  have hN := hX.ncard_omittedPairs_eq_of_seven h4 h7 hcap
  have hb := hX.three_mul_ncard_omittedPairs_le h4 (by omega)
  rw [h7] at hb
  have hb' : ((omittedPairs X).ncard : ℤ) ≤ 4 := by exact_mod_cast (by omega : _ ≤ 4)
  linarith

/-- **Part (e)**: for a four-polytope with seven vertices and four omitted
pairs, the vertices are seven distinct points `a, b, c, d₁, d₂, d₃, d₄` with omitted pairs
`{ac, bc, d₁d₂, d₃d₄}` (`Γ = P₃ ⊔ K₂ ⊔ K₂`) or `{ac, bc, d₁d₃, d₂d₃}` (`Γ = P₃ ⊔ P₃ ⊔ K₁`, with
`d₄` isolated). By (a) the omitted pairs are two-element sets of vertices, none meeting two
others; the rest is finite combinatorics. No cap is needed. -/
theorem exists_labels_of_ncard_omittedPairs_eq_four [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h7 : (extremePoints ℝ X).ncard = 7)
    (hN : (omittedPairs X).ncard = 4) :
    ∃ a b c d1 d2 d3 d4 : E, [a, b, c, d1, d2, d3, d4].Nodup ∧
      extremePoints ℝ X = {a, b, c, d1, d2, d3, d4} ∧
      (omittedPairs X = {{a, c}, {b, c}, {d1, d2}, {d3, d4}} ∨
        omittedPairs X = {{a, c}, {b, c}, {d1, d3}, {d2, d3}}) :=
  exists_labels_of_ncard_eq_four hX.extremePoints_finite h7
    (fun _ hD ↦ hX.subset_and_ncard_of_mem_omittedPairs h4 h7.ge hD)
    (fun _ h₁ _ h₂ _ h₃ h12 h13 h23 hm ↦
      hX.inter_eq_empty_of_mem_omittedPairs h4 h7.ge h₁ h₂ h₃ h12 h13 h23 hm) hN

/-- **The omitted pairs as omitted sets** (the polar type weights lemma (b), clause (ii)): a set
`{x, u}` is an omitted pair of `X` iff `x ≠ u` and some face `G` of rank `4` has
`V(X) \ G = {x, u}`. The extreme points of a face are those of `X` lying in it
(`IsFaceOf.extremePoints_eq`), and the cardinalities add up
(`Set.ncard_sdiff_add_ncard_of_subset`). -/
theorem pair_mem_omittedPairs_iff (hX : PolytopeSet X) {x u : E} :
    ({x, u} : Set E) ∈ omittedPairs X ↔
      x ≠ u ∧ ∃ G : Face X, G.rank = 4 ∧ extremePoints ℝ X \ (G : Set E) = {x, u} := by
  have hfin := hX.extremePoints_finite
  have hdiff : ∀ G : Face X, extremePoints ℝ X \ extremePoints ℝ (G : Set E) =
      extremePoints ℝ X \ (G : Set E) := fun G ↦ by
    have hV : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ X :=
      G.isFaceOf.extremePoints_eq
    rw [hV]
    ext y
    simp only [mem_sdiff, mem_inter_iff, not_and]
    tauto
  have hcard : ∀ G : Face X, (extremePoints ℝ X \ extremePoints ℝ (G : Set E)).ncard +
      (extremePoints ℝ (G : Set E)).ncard = (extremePoints ℝ X).ncard := fun G ↦
    Set.ncard_sdiff_add_ncard_of_subset G.isFaceOf.isExtreme.extremePoints_subset_extremePoints
      hfin
  constructor
  · rintro ⟨G, hG, hc, hD⟩
    have h2 : ({x, u} : Set E).ncard = 2 := by
      have := hcard G
      rw [← hD] at this
      omega
    refine ⟨fun h ↦ ?_, G, hG, by rw [← hdiff, ← hD]⟩
    rw [h, Set.pair_eq_singleton, Set.ncard_singleton] at h2
    omega
  · rintro ⟨hxu, G, hG, hGc⟩
    refine ⟨G, hG, ?_, by rw [hdiff, hGc]⟩
    have := hcard G
    rw [hdiff, hGc, Set.ncard_pair hxu] at this
    omega

end PolytopeSet

end KalaiD5
