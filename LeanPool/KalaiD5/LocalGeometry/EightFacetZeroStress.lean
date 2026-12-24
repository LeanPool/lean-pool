/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.EightFacetPackingGap
public import LeanPool.KalaiD5.LocalGeometry.TetrahedralIncidence

/-!
# Zero stress at eight vertices and eight facets with a disjoint pair

Let `X` be a polytope of dimension `4` with `f_0(X) = f_3(X) = 8` (`v = e = 3`), and let `G, G'` be
facets of `X` with disjoint vertex sets. Then `g = toricG2 X = 0`. Write `u, z` for `charge X`,
`flagDefect X` and `D = disjointFacetPairs X = 2 d(X)` (ordered pairs).

* Step 1 (`two_le_disjointFacetPairs`). `G ∩ G'` is a face with vertex set `V(G) ∩ V(G') = ∅`
  (`IsFaceOf.extremePoints_inter`), hence empty, since a nonempty polytope has a vertex
  (`PolytopeSet.extremePoints_nonempty`); so `(G, G')` is an ordered disjoint pair and `D ≥ 2`
  (`disjointFacetPairs_eq_two_mul`). If `g ≥ 1`, then `g = v - 3 e + z + u`
  (`toricG2_eq_of_finrank_eq_four`) and the packing bound `D + 2 g + 2 max(u, z) ≤ e (e + 1)`
  (`disjointFacetPairs_add_le_max`) give `g = 1` and `{u, z} = {3, 4}`.
* Step 2. `(u, z) = (3, 4)` contradicts `D + 2 g ≤ 2`
  (`disjointFacetPairs_add_two_mul_toricG2_le_two`).
* Step 3. At `(u, z) = (4, 3)` the charge packing `D + 2 g + 2 u ≤ e (e + 1)` is an equality, so
  every label `(α_w, β_w)` is `(0, 0)`, `(1, 1)` or `(2, 1)` (`packing_charge_eq_iff`), with `6`
  vertices of label `(1, 1)` and `1` of label `(2, 1)` (`ncard_label_of_packing_charge_eq`), hence
  `1` of label `(0, 0)`.
* Step 4 (`false_of_charge_four_three`). In the intrinsic polar `Y` (`exists_polar_vertexFacets`)
  the facets are the `Φ w`, with `(f_0, f_1, f_2)(Φ w) = (β_w + 4, α_w + β_w + 6, α_w + 4)`. So
  every facet has at most five vertices, exactly one facet has four vertices and exactly one has
  five
  vertices and nine edges (`natCard_facets_eq_ncard`), and `#T + 2 #Z = 3`;
  `natCard_tetrahedra_eq_three_of_le_three` then gives `#Z = 0`, a contradiction.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-! ### Step 1: a vertex-disjoint pair of facets -/

/-- Two faces of rank `4` with disjoint vertex sets give at least two ordered pairs of disjoint
facets: `G ∩ G'` is a face whose vertex set `V(G) ∩ V(G')` is empty, so it is empty. -/
private theorem two_le_disjointFacetPairs (hX : PolytopeSet X) {G G' : Face X} (hG : G.rank = 4)
    (hG' : G'.rank = 4)
    (hGG' : Disjoint (extremePoints ℝ (G : Set E)) (extremePoints ℝ (G' : Set E))) :
    2 ≤ disjointFacetPairs X := by
  have hdisj : Disjoint (G : Set E) (G' : Set E) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hP : PolytopeSet ((G : Set E) ∩ G') := (G.isFaceOf.inter G'.isFaceOf).polytopeSet hX
    obtain ⟨y, hy⟩ := hP.extremePoints_nonempty (Set.nonempty_iff_ne_empty.2 hne)
    have hy' := (Set.ext_iff.1 (G.isFaceOf.extremePoints_inter G'.isFaceOf) y).1 hy
    exact Set.disjoint_left.1 hGG' hy'.1 hy'.2
  have := hX.finite_face
  have : Nonempty {p : Face X × Face X //
      p.1.rank = 4 ∧ p.2.rank = 4 ∧ Disjoint (p.1 : Set E) (p.2 : Set E)} :=
    ⟨⟨(G, G'), hG, hG', hdisj⟩⟩
  have hpos : 0 < disjointFacetPairs X := Nat.card_pos
  have := hX.disjointFacetPairs_eq_two_mul
  omega

/-! ### Step 4: the polar census -/

/-- The facets of `Y` with a property `p` correspond to the vertices `w` of `X` with `p (Φ w)`,
for a map `Φ` from the vertices of `X` onto the facets of `Y`, injective on the vertices. -/
private theorem natCard_facets_eq_ncard {F : Type*} [AddCommGroup F] [Module ℝ F] {Y : Set F}
    (Φ : E → Face Y) (hsurj : ∀ H : Face Y, H.rank = 4 → ∃ w ∈ extremePoints ℝ X, Φ w = H)
    (hinj : ∀ w ∈ extremePoints ℝ X, ∀ w' ∈ extremePoints ℝ X, Φ w = Φ w' → w = w')
    (hrank : ∀ w ∈ extremePoints ℝ X, (Φ w).rank = 4) (p : Face Y → Prop) :
    Nat.card {H : Face Y // H.rank = 4 ∧ p H} = {w ∈ extremePoints ℝ X | p (Φ w)}.ncard := by
  have himage : Φ '' {w ∈ extremePoints ℝ X | p (Φ w)} = {H : Face Y | H.rank = 4 ∧ p H} := by
    ext H
    constructor
    · rintro ⟨w, ⟨hw, hp⟩, rfl⟩
      exact ⟨hrank w hw, hp⟩
    · rintro ⟨hH, hp⟩
      obtain ⟨w, hw, rfl⟩ := hsurj H hH
      exact ⟨w, ⟨hw, hp⟩, rfl⟩
  have hinjOn : Set.InjOn Φ {w ∈ extremePoints ℝ X | p (Φ w)} :=
    fun w hw w' hw' h ↦ hinj w hw.1 w' hw'.1 h
  rw [← hinjOn.ncard_image, himage]
  exact Nat.card_coe_set_eq {H : Face Y | H.rank = 4 ∧ p H}

/-- **Step 4 of the eight facet zero stress lemma**: a polytope of dimension `4` with eight
vertices,
every vertex label in `{(0, 0), (1, 1), (2, 1)}`, six vertices of label `(1, 1)` and one of label
`(2, 1)` does not exist. In its intrinsic polar every facet has at most five vertices, one facet is
a tetrahedron and one has five vertices and nine edges, against
`natCard_tetrahedra_eq_three_of_le_three`. -/
private theorem false_of_charge_four_three (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h8 : (extremePoints ℝ X).ncard = 8)
    (hlab : ∀ w ∈ extremePoints ℝ X,
      (degreeExcess X w, facetExcess X w) ∈ ({(0, 0), (1, 1), (2, 1)} : Set (ℤ × ℤ)))
    (h11 : {w ∈ extremePoints ℝ X | (degreeExcess X w, facetExcess X w) = (1, 1)}.ncard = 6)
    (h21 : {w ∈ extremePoints ℝ X | (degreeExcess X w, facetExcess X w) = (2, 1)}.ncard = 1) :
    False := by
  set A : ℤ × ℤ → Set E :=
    fun q ↦ {w ∈ extremePoints ℝ X | (degreeExcess X w, facetExcess X w) = q}
  have hfin : ∀ q, (A q).Finite := fun q ↦ hX.extremePoints_finite.subset fun w hw ↦ hw.1
  have hdis : ∀ q q', q ≠ q' → Disjoint (A q) (A q') := fun q q' hqq' ↦
    Set.disjoint_left.2 fun w hw hw' ↦ hqq' (hw.2.symm.trans hw'.2)
  -- the vertices split by label
  have hsplit : extremePoints ℝ X = A (0, 0) ∪ (A (1, 1) ∪ A (2, 1)) := by
    ext w
    constructor
    · intro hw
      have := hlab w hw
      simp only [mem_insert_iff, mem_singleton_iff] at this
      rcases this with h | h | h
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr (Or.inl ⟨hw, h⟩)
      · exact Or.inr (Or.inr ⟨hw, h⟩)
    · rintro (h | h | h) <;> exact h.1
  have h11' : (A (1, 1)).ncard = 6 := h11
  have h21' : (A (2, 1)).ncard = 1 := h21
  have h00 : (A (0, 0)).ncard = 1 := by
    have h := congrArg Set.ncard hsplit
    rw [Set.ncard_union_eq (Set.disjoint_union_right.2
        ⟨hdis _ _ (by decide), hdis _ _ (by decide)⟩) (hfin _) ((hfin _).union (hfin _)),
      Set.ncard_union_eq (hdis _ _ (by decide)) (hfin _) (hfin _), h8] at h
    omega
  -- the intrinsic polar
  obtain ⟨Y, Φ, hY, hYd, -, hsurj, hinj, hfac, -⟩ := hX.exists_polar_vertexFacets h4
  have hrank : ∀ w ∈ extremePoints ℝ X, (Φ w).rank = 4 := fun w hw ↦ (hfac w hw).1
  have hcap : ∀ H : Face Y, H.rank = 4 →
      (extremePoints ℝ (H : Set (Module.Dual ℝ (vectorSpan ℝ X)))).ncard ≤ 5 := fun H hH ↦ by
    obtain ⟨w, hw, rfl⟩ := hsurj H hH
    obtain ⟨-, h0, -, -⟩ := hfac w hw
    have := hlab w hw
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at this
    omega
  -- one tetrahedron
  have hT : Nat.card {H : Face Y // H.rank = 4 ∧
      (extremePoints ℝ (H : Set (Module.Dual ℝ (vectorSpan ℝ X)))).ncard = 4} = 1 := by
    rw [natCard_facets_eq_ncard Φ hsurj hinj hrank, ← h00]
    congr 1
    ext w
    refine and_congr_right fun hw ↦ ?_
    obtain ⟨-, h0, -, -⟩ := hfac w hw
    have := hlab w hw
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at this ⊢
    omega
  -- one bipyramid
  have hZ : Nat.card {H : Face Y // H.rank = 4 ∧
      (extremePoints ℝ (H : Set (Module.Dual ℝ (vectorSpan ℝ X)))).ncard = 5 ∧
        Nat.card {K : Face (H : Set (Module.Dual ℝ (vectorSpan ℝ X))) // K.rank = 2} = 9} =
      1 := by
    rw [natCard_facets_eq_ncard Φ hsurj hinj hrank, ← h21]
    congr 1
    ext w
    refine and_congr_right fun hw ↦ ?_
    obtain ⟨-, h0, h1, -⟩ := hfac w hw
    have := hlab w hw
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at this ⊢
    omega
  have := (hY.natCard_tetrahedra_eq_three_of_le_three hYd hcap
    (by rw [hT, hZ]; norm_num)).2
  omega

/-! ### The lemma -/

/-- **The eight facet zero stress lemma** (the eight facet packing gaps corollary, last sentence): a
four-polytope with eight vertices, eight facets and two vertex-disjoint facets has `g = 0`. -/
theorem toricG2_eq_zero_of_disjoint_facets {X : Set E} (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hv : vertexSurplus X = 3) (he : facetSurplus X = 3)
    {G G' : Face X} (hG : G.rank = 4) (hG' : G'.rank = 4)
    (hGG' : Disjoint (extremePoints ℝ (G : Set E)) (extremePoints ℝ (G' : Set E))) :
    toricG2 X = 0 := by
  have hD : (2 : ℤ) ≤ disjointFacetPairs X := by
    exact_mod_cast two_le_disjointFacetPairs hX hG hG' hGG'
  have hg0 := hX.toricG2_nonneg (by omega)
  have hsig := hX.toricG2_eq_of_finrank_eq_four h4
  have hmax := hX.disjointFacetPairs_add_le_max h4
  have hu := hX.disjointFacetPairs_add_le_charge h4
  have hm1 := le_max_left (charge X) (flagDefect X)
  have hm2 := le_max_right (charge X) (flagDefect X)
  rw [he] at hmax hu
  rw [hv, he] at hsig
  by_contra hg
  -- Step 1: `g = 1` and `{u, z} = {3, 4}`
  have hg1 : toricG2 X = 1 := by omega
  have huz : (charge X = 3 ∧ flagDefect X = 4) ∨ (charge X = 4 ∧ flagDefect X = 3) := by omega
  rcases huz with ⟨hu3, hz4⟩ | ⟨hu4, hz3⟩
  · -- Step 2: `(u, z) = (3, 4)`
    have := hX.disjointFacetPairs_add_two_mul_toricG2_le_two h4 he hu3 hz4
    omega
  · -- Step 3: `(u, z) = (4, 3)`, equality in the charge packing
    have heq : (disjointFacetPairs X : ℤ) + 2 * toricG2 X + 2 * charge X =
        facetSurplus X * (facetSurplus X + 1) := by
      rw [he]
      omega
    have hlab := (hX.packing_charge_eq_iff h4).1 heq
    obtain ⟨h11, h21⟩ := hX.ncard_label_of_packing_charge_eq h4 heq
    exact false_of_charge_four_three hX h4 (by unfold vertexSurplus at hv; omega) hlab
      (by omega) (by omega)

end PolytopeSet

end KalaiD5
