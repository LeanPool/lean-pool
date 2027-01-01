/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.PairCount
public import LeanPool.KalaiD5.Geometry.FewFacets
public import LeanPool.KalaiD5.LocalGeometry.SparseFacets
public import LeanPool.KalaiD5.LocalGeometry.SquareRemainder

/-!
# Two disjoint noncofacial pairs at the zero square-cost floor

This is Steps 1-2 of the zero-square structure theorem, read on `F` itself (the source argument
works on the polar `H = F°`).

Let `X` be a polytope of dimension `4` with `f₀ = 8`, `f₁ = 20`, `f₃ = 8` whose facets have at most
five vertices. Then `exists_noncofacial_pairs_of_zeroSquare` gives four distinct vertices
`x, x', y, y'` such that every facet contains exactly one of `x, x'` and exactly one of `y, y'`.

* Step 1 (counts): `signature_of_sparse` and `natCard_facetKinds_of_sparse` give `u = 4`,
  `g = 0`, `e = 3`, four square-pyramidal, two bipyramidal and two tetrahedral facets. With
  `M(Y) = f₀(Y) (f₀(Y) - 1) - 2 f₁(Y)` (`nonEdgePairs`), the facets contribute `M = 4, 2, 0` on the
  three kinds (`natCard_rank_eq_choose`, `five_vertex_counts`), so `∑_G M(G) = 20`. A `2`-face has
  three or four vertices and `f₁ = f₀` (a polygon), so `M(C) = 4 (f₀(C) - 3)` and
  `∑_C M(C) = 4 Δ₂ = 8` (`twoFaceExcess_eq_toricG2_add_of_finrank_eq_four`).
* Step 2 (two pairs): `ncard_noncofacial_eq_of_finrank_eq_four` counts `16 - 20 + 8 = 4`
  ordered noncofacial pairs. For a noncofacial pair the facet sets of its two vertices are disjoint
  and have at least four members each (`finrank_le_natCard_facets_mem`), so they split the eight
  facets, and a vertex separated from the pair by no facet is determined
  (`exists_facet_mem_notMem`);
  hence the two unordered pairs are disjoint.

All counts are compared in `ℤ`, or in `ℕ` without subtraction.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- `V S`: the vertices (extreme points) of `S`. -/
local notation "V" => extremePoints ℝ

namespace PolytopeSet

variable {X : Set E}

/-- `M(Y) = f₀(Y) (f₀(Y) - 1) - 2 f₁(Y)`: the ordered count of non-edge vertex pairs of `Y`, the
summand of `ncard_noncofacial_eq_of_finrank_eq_four`. -/
private noncomputable def nonEdgePairs (Y : Set E) : ℤ :=
  ((V Y).ncard : ℤ) * (((V Y).ncard : ℤ) - 1) - 2 * (Nat.card {G : Face Y // G.rank = 2} : ℤ)

/-! ### Step 1: the two sums of `M` -/

omit [FiniteDimensional ℝ E] in
/-- A facet `R` of a four-polytope with at most five vertices has `M(R) = 4` for a square pyramid,
`2` for a bipyramid and `0` for a tetrahedron. -/
private theorem nonEdgePairs_facet (hX : PolytopeSet X)
    (hcap : ∀ G : Face X, G.rank = 4 → (V (G : Set E)).ncard ≤ 5) {R : Face X} (hR : R.rank = 4) :
    nonEdgePairs (R : Set E) =
      4 * (if (V (R : Set E)).ncard = 5 ∧ Nat.card {K : Face (R : Set E) // K.rank = 2} = 8
        then 1 else 0) +
      2 * (if (V (R : Set E)).ncard = 5 ∧ Nat.card {K : Face (R : Set E) // K.rank = 2} = 9
        then 1 else 0) := by
  have hne : (R : Set E).Nonempty := R.nonempty_of_rank_eq_add_one (k := 3) hR
  have h3 := R.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hR
  have hP : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  have hlow := hP.finrank_vectorSpan_add_one_le_ncard hne
  have hup := hcap R hR
  rw [h3] at hlow
  by_cases h4' : (V (R : Set E)).ncard = 4
  · have h := hP.natCard_rank_eq_choose (by omega : (V (R : Set E)).ncard =
      finrank ℝ (vectorSpan ℝ (R : Set E)) + 1) 2
    rw [h3] at h
    norm_num [Nat.choose] at h
    simp [nonEdgePairs, h4', h]
  · have h5 : (V (R : Set E)).ncard = 5 := by omega
    obtain ⟨hf, -, -⟩ := five_vertex_counts hP h3 h5
    rcases hf with ⟨h2, -⟩ | ⟨h2, -⟩ <;> simp [nonEdgePairs, h5, h2]

omit [FiniteDimensional ℝ E] in
/-- Counting the facets satisfying `p` as the indicator sum over the facets. -/
private theorem natCard_facets_and_eq_sum (p : Face X → Prop) [DecidablePred p]
    [Fintype {R : Face X // R.rank = 4}] :
    (Nat.card {G : Face X // G.rank = 4 ∧ p G} : ℤ) =
      ∑ R : {R : Face X // R.rank = 4}, if p R then (1 : ℤ) else 0 := by
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun G : Face X ↦ G.rank = 4) p),
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  push_cast
  rfl

variable (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
  (hn8 : (V X).ncard = 8) (h20 : Nat.card {K : Face X // K.rank = 2} = 20)
  (hf8 : Nat.card {K : Face X // K.rank = 4} = 8)
  (hcap : ∀ G : Face X, G.rank = 4 → (V (G : Set E)).ncard ≤ 5)

include hX h4 hn8 h20 hf8 hcap

omit [FiniteDimensional ℝ E] in
/-- The facets contribute `∑_G M(G) = 4 · 4 + 2 · 2 = 20`: four square pyramids and two bipyramids
(`natCard_facetKinds_of_sparse` with `e = 3`). -/
private theorem finsum_nonEdgePairs_facets :
    ∑ᶠ K : {K : Face X // K.rank = 4}, nonEdgePairs (K.val : Set E) = 20 := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {K : Face X // K.rank = 4}
  obtain ⟨hS, hZ, -⟩ := natCard_facetKinds_of_sparse hX h4 hn8 h20.le hcap
  have he : facetSurplus X = 3 := by
    unfold facetSurplus
    rw [hf8]
    norm_num
  rw [he] at hZ
  have hS' := natCard_facets_and_eq_sum (X := X) fun G ↦
    (V (G : Set E)).ncard = 5 ∧ Nat.card {K : Face (G : Set E) // K.rank = 2} = 8
  have hZ' := natCard_facets_and_eq_sum (X := X) fun G ↦
    (V (G : Set E)).ncard = 5 ∧ Nat.card {K : Face (G : Set E) // K.rank = 2} = 9
  rw [finsum_eq_sum_of_fintype,
    Finset.sum_congr rfl fun K _ ↦ nonEdgePairs_facet hX hcap K.property, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← hS', ← hZ', hS, hZ]
  norm_num

omit [FiniteDimensional ℝ E] hn8 h20 hf8 in
/-- A `2`-face of a four-polytope with facets of at most five vertices has at most four vertices:
it lies in a facet, which has strictly more. -/
private theorem ncard_twoFace_le_four (hne : X.Nonempty) {C : Face X} (hC : C.rank = 3) :
    (V (C : Set E)).ncard ≤ 4 := by
  set T : Face X := ⟨X, IsFaceOf.self hX.convex⟩
  have hTrank : T.rank = 5 := by
    rw [Face.rank_eq_finrank_vectorSpan_add_one T hne]
    change finrank ℝ (vectorSpan ℝ X) + 1 = 5
    omega
  have h2 := Face.ncard_covers_eq_two_of_rank_add_two hX C (by rw [hC, hTrank])
  obtain ⟨G, hCG, hG⟩ := Set.nonempty_of_ncard_ne_zero (by omega : _ ≠ 0) |>.mono
    (fun _ h ↦ h : {H : Face X | C < H ∧ H.rank = C.rank + 1} ⊆ _)
  rw [hC] at hG
  have := ncard_lt_ncard (Face.extremePoints_ssubset_of_lt hX hCG)
    (G.isFaceOf.polytopeSet hX).extremePoints_finite
  have := hcap G hG
  omega

omit [FiniteDimensional ℝ E] hn8 h20 hf8 in
/-- A `2`-face has `M(C) = 4 (f₀(C) - 3)`: it is a polygon, with `f₁ = f₀`, and `f₀ ∈ {3, 4}`. -/
private theorem nonEdgePairs_twoFace (hne : X.Nonempty) {C : Face X} (hC : C.rank = 3) :
    nonEdgePairs (C : Set E) = 4 * (((V (C : Set E)).ncard : ℤ) - 3) := by
  have h3 := hX.three_le_ncard_extremePoints_twoFace C hC
  have h4' := ncard_twoFace_le_four hX h4 hcap hne hC
  have hedges : Nat.card {G : Face (C : Set E) // G.rank = 2} = (V (C : Set E)).ncard :=
    (C.isFaceOf.polytopeSet hX).natCard_polygon_edges
      (C.finrank_vectorSpan_of_rank_eq_add_one (k := 2) hC)
  unfold nonEdgePairs
  rw [hedges]
  rcases (by omega : (V (C : Set E)).ncard = 3 ∨ (V (C : Set E)).ncard = 4) with h | h <;>
    rw [h] <;> norm_num

omit [FiniteDimensional ℝ E] hf8 in
/-- The `2`-faces contribute `∑_C M(C) = 4 Δ₂ = 8`, as `Δ₂ = g + 2v - u = 2`. -/
private theorem finsum_nonEdgePairs_twoFaces :
    ∑ᶠ T : {T : Face X // T.rank = 3}, nonEdgePairs (T.val : Set E) = 8 := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {T : Face X // T.rank = 3}
  obtain ⟨-, hu, hg, -⟩ := signature_of_sparse hX h4 hn8 h20.le hcap
  have hv : vertexSurplus X = 3 := by simp [vertexSurplus, hn8]
  have hΔ := hX.twoFaceExcess_eq_toricG2_add_of_finrank_eq_four h4
  rw [hu, hg, hv] at hΔ
  have hne : X.Nonempty := (nonempty_of_ncard_ne_zero (by omega : (V X).ncard ≠ 0)).mono
    extremePoints_subset
  rw [twoFaceExcess, finsum_eq_sum_of_fintype] at hΔ
  rw [finsum_eq_sum_of_fintype,
    Finset.sum_congr rfl fun T _ ↦ nonEdgePairs_twoFace hX h4 hcap hne T.property, ← Finset.mul_sum,
        hΔ]
  norm_num

omit [FiniteDimensional ℝ E] in
/-- There are exactly four ordered pairs of distinct noncofacial vertices: `16 - 20 + 8`. -/
private theorem ncard_noncofacial_eq_four :
    {p : E × E | p.1 ∈ V X ∧ p.2 ∈ V X ∧ p.1 ≠ p.2 ∧
      ∀ G : Face X, p.1 ∈ (G : Set E) → p.2 ∈ (G : Set E) → (G : Set E) = X}.ncard = 4 := by
  have h := hX.ncard_noncofacial_eq_of_finrank_eq_four h4
  have h1 := finsum_nonEdgePairs_facets hX h4 hn8 h20 hf8 hcap
  have h2 := finsum_nonEdgePairs_twoFaces hX h4 hn8 h20 hcap
  have h0 : ((V X).ncard : ℤ) * (((V X).ncard : ℤ) - 1) -
      2 * (Nat.card {G : Face X // G.rank = 2} : ℤ) = 16 := by
    rw [hn8, h20]
    norm_num
  unfold nonEdgePairs at h1 h2
  rw [h0, h1, h2] at h
  omega

/-! ### Step 2: the two pairs -/

omit [FiniteDimensional ℝ E] hn8 h20 hf8 hcap in
/-- A pair of vertices lying in no common facet: every facet contains at most one of them. -/
private theorem not_mem_both_of_noncofacial {a b : E}
    (hab : ∀ G : Face X, a ∈ (G : Set E) → b ∈ (G : Set E) → (G : Set E) = X)
    (hne : X.Nonempty) {G : Face X} (hG : G.rank = 4) : ¬(a ∈ (G : Set E) ∧ b ∈ (G : Set E)) := by
  rintro ⟨ha, hb⟩
  have := (Face.coe_eq_iff_rank_eq hX hne G).1 (hab G ha hb)
  omega

omit [FiniteDimensional ℝ E] hn8 h20 hcap in
/-- For a noncofacial pair `a, b` of vertices, every facet contains exactly one of them. The two
facet sets are disjoint, each has at least four members (`finrank_le_natCard_facets_mem`), and there
are eight facets. -/
private theorem mem_or_of_noncofacial {a b : E} (ha : a ∈ V X) (hb : b ∈ V X)
    (hab : ∀ G : Face X, a ∈ (G : Set E) → b ∈ (G : Set E) → (G : Set E) = X)
    {G : Face X} (hG : G.rank = 4) : a ∈ (G : Set E) ∨ b ∈ (G : Set E) := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite (Face X)
  have hne : X.Nonempty := ⟨a, extremePoints_subset ha⟩
  set A := Finset.univ.filter fun G : Face X ↦ G.rank = 4 ∧ a ∈ (G : Set E)
  set B := Finset.univ.filter fun G : Face X ↦ G.rank = 4 ∧ b ∈ (G : Set E)
  set F := Finset.univ.filter fun G : Face X ↦ G.rank = 4
  have hF : F.card = 8 := by
    rw [← hf8, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard : ∀ v ∈ V X, 4 ≤ (Finset.univ.filter fun G : Face X ↦ G.rank = 4 ∧
      v ∈ (G : Set E)).card := fun v hv ↦ by
    have := finrank_le_natCard_facets_mem hX hv
    rw [h4] at this
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  have hdisj : Disjoint A B := Finset.disjoint_left.2 fun G hGA hGB ↦
    not_mem_both_of_noncofacial hX h4 hab hne (Finset.mem_filter.1 hGA).2.1
      ⟨(Finset.mem_filter.1 hGA).2.2, (Finset.mem_filter.1 hGB).2.2⟩
  have hsub : A ∪ B ⊆ F := fun G hG ↦ by
    rcases Finset.mem_union.1 hG with h | h <;> simpa [F] using (Finset.mem_filter.1 h).2.1
  have hAB : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
  have hA : 4 ≤ A.card := hcard a ha
  have hB : 4 ≤ B.card := hcard b hb
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hGF : G ∈ F := by simpa [F] using hG
  rw [← heq] at hGF
  rcases Finset.mem_union.1 hGF with h | h
  · exact Or.inl (Finset.mem_filter.1 h).2.2
  · exact Or.inr (Finset.mem_filter.1 h).2.2

omit [FiniteDimensional ℝ E] hn8 h20 hcap in
/-- Two noncofacial pairs `a, b` and `a, d` sharing a vertex have `b = d`: each facet containing
`b` avoids `a`, hence contains `d`, and distinct vertices are separated by a facet
(`exists_facet_mem_notMem`). -/
private theorem eq_of_noncofacial {a b d : E} (ha : a ∈ V X) (hb : b ∈ V X) (hd : d ∈ V X)
    (hab : ∀ G : Face X, a ∈ (G : Set E) → b ∈ (G : Set E) → (G : Set E) = X)
    (had : ∀ G : Face X, a ∈ (G : Set E) → d ∈ (G : Set E) → (G : Set E) = X) : b = d := by
  by_contra hne
  have hne' : X.Nonempty := ⟨a, extremePoints_subset ha⟩
  obtain ⟨G, hG, hbG, hdG⟩ := exists_facet_mem_notMem hX hb (extremePoints_subset hd)
    (Ne.symm hne)
  rw [h4] at hG
  have h2 := mem_or_of_noncofacial hX h4 hf8 ha hd had hG
  have h3 := not_mem_both_of_noncofacial hX h4 hab hne' hG
  tauto

omit [FiniteDimensional ℝ E] in
/-- **(a), the pairs** (Steps 1-2): a
four-polytope `X` with `f₀ = 8`, `f₁ = 20`, `f₃ = 8` and every facet with at most five vertices has
two disjoint noncofacial pairs `{x, x'}`, `{y, y'}` of vertices, and every facet contains exactly
one
of `x, x'` and exactly one of `y, y'`. There are `16 - 20 + 8 = 4` ordered noncofacial pairs
(`ncard_noncofacial_eq_of_finrank_eq_four`, with the facet and `2`-face sums computed from
`natCard_facetKinds_of_sparse` and `twoFaceExcess_eq_toricG2_add_of_finrank_eq_four`), i.e. two
unordered pairs; a vertex common to both would force the other two to coincide. -/
theorem exists_noncofacial_pairs_of_zeroSquare :
    ∃ x x' y y' : E, [x, x', y, y'].Nodup ∧ x ∈ V X ∧ x' ∈ V X ∧ y ∈ V X ∧ y' ∈ V X ∧
      ∀ G : Face X, G.rank = 4 →
        (x ∈ (G : Set E) ↔ x' ∉ (G : Set E)) ∧ (y ∈ (G : Set E) ↔ y' ∉ (G : Set E)) := by
  classical
  set S := {p : E × E | p.1 ∈ V X ∧ p.2 ∈ V X ∧ p.1 ≠ p.2 ∧
    ∀ G : Face X, p.1 ∈ (G : Set E) → p.2 ∈ (G : Set E) → (G : Set E) = X} with hS
  have hS4 : S.ncard = 4 := ncard_noncofacial_eq_four hX h4 hn8 h20 hf8 hcap
  have hfin : S.Finite := Set.finite_of_ncard_ne_zero (by omega)
  obtain ⟨⟨x, x'⟩, hp⟩ : S.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨hx, hx', hxx', hcof⟩ := hp
  have hlt : ({(x, x'), (x', x)} : Set (E × E)).ncard < S.ncard := by
    have := Set.ncard_insert_le (x, x') ({(x', x)} : Set (E × E))
    rw [Set.ncard_singleton] at this
    omega
  obtain ⟨⟨y, y'⟩, ⟨hy, hy', hyy', hcof'⟩, hqn⟩ :=
    Set.exists_mem_notMem_of_ncard_lt_ncard hlt (Set.toFinite _)
  have n1 : ¬(y = x ∧ y' = x') := by
    rintro ⟨rfl, rfl⟩
    exact hqn (Set.mem_insert _ _)
  have n2 : ¬(y = x' ∧ y' = x) := by
    rintro ⟨rfl, rfl⟩
    exact hqn (Set.mem_insert_of_mem _ rfl)
  have hswap : ∀ {a b : E}, (∀ G : Face X, a ∈ (G : Set E) → b ∈ (G : Set E) → (G : Set E) = X) →
      ∀ G : Face X, b ∈ (G : Set E) → a ∈ (G : Set E) → (G : Set E) = X :=
    fun h G h1 h2 ↦ h G h2 h1
  have hne : X.Nonempty := ⟨x, extremePoints_subset hx⟩
  have hiff : ∀ {a b : E}, a ∈ V X → b ∈ V X →
      (∀ G : Face X, a ∈ (G : Set E) → b ∈ (G : Set E) → (G : Set E) = X) →
      ∀ G : Face X, G.rank = 4 → (a ∈ (G : Set E) ↔ b ∉ (G : Set E)) := fun ha hb h G hG ↦
    ⟨fun h1 h2 ↦ not_mem_both_of_noncofacial hX h4 h hne hG ⟨h1, h2⟩,
      fun h1 ↦ (mem_or_of_noncofacial hX h4 hf8 ha hb h hG).resolve_right h1⟩
  -- two noncofacial pairs with a common vertex are equal
  have key : ∀ {a b c d : E}, a ∈ V X → b ∈ V X → d ∈ V X →
      (∀ G : Face X, a ∈ (G : Set E) → b ∈ (G : Set E) → (G : Set E) = X) →
      (∀ G : Face X, c ∈ (G : Set E) → d ∈ (G : Set E) → (G : Set E) = X) → a = c → b = d := by
    rintro a b c d ha hb hd hab hcd rfl
    exact eq_of_noncofacial hX h4 hf8 ha hb hd hab hcd
  have hcx : ∀ G : Face X, x ∈ (G : Set E) → x' ∈ (G : Set E) → (G : Set E) = X := hcof
  have hcy : ∀ G : Face X, y ∈ (G : Set E) → y' ∈ (G : Set E) → (G : Set E) = X := hcof'
  have e1 : y ≠ x := fun h ↦ n1 ⟨h, (key hx hx' hy' hcx hcy h.symm).symm⟩
  have e2 : y' ≠ x := fun h ↦ n2 ⟨(key hx hx' hy hcx (hswap hcy) h.symm).symm, h⟩
  have e3 : y ≠ x' := fun h ↦ n2 ⟨h, (key hx' hx hy' (hswap hcx) hcy h.symm).symm⟩
  have e4 : y' ≠ x' := fun h ↦ n1 ⟨(key hx' hx hy (hswap hcx) (hswap hcy) h.symm).symm, h⟩
  have hxx'' : x ≠ x' := hxx'
  have hyy'' : y ≠ y' := hyy'
  refine ⟨x, x', y, y', ?_, hx, hx', hy, hy', fun G hG ↦
    ⟨hiff hx hx' hcx G hG, hiff hy hy' hcy G hG⟩⟩
  simp [List.nodup_cons, hxx'', hyy'', e1.symm, e2.symm, e3.symm, e4.symm]

end PolytopeSet

end KalaiD5
