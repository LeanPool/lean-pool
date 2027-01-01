/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.DifferenceMoment
public import LeanPool.KalaiD5.Endpoints.SixteenTwentyMoments
public import LeanPool.KalaiD5.LocalGeometry.SevenVertexMoments
public import LeanPool.KalaiD5.LocalGeometry.SignedIntersections
public import LeanPool.KalaiD5.LocalGeometry.SmallFacetEdges

/-!
# Every facet of the saturated `(16, 20)` shore is a seven-vertex pyramid

Let `X` be as in (S): a full-dimensional polytope centred at `0` in a five-dimensional space, with
sixteen vertices, twenty facets, `x(X) = 36`, `x(X°) = 24`, and no full facet of type `Δ₃ × Δ₁` or
a pyramid. At a node `π = {F, -F}` (an antipodal pair of facets) write `v, u, e, g` for the vertex
surplus, charge, facet surplus and `g₂^tor` of `F`.

`CentralAt.sixteen_twenty_pyramids`: `τ(X) = 2`; `g = 0` at every facet of `X°`; every facet `N` of
`X` has seven vertices, is a pyramid and has charge `1` or `2`; and at most two nodes are high.

The inputs are `CentralAt.toricTau_eq_two_of_sixteen_twenty` (`τ = 2`, at most two high nodes),
`CentralAt.charge_eq_facetSurplus_of_sixteen_twenty` (`k = 2`, `u = e`),
`CentralAt.sixteen_twenty_ledger` (`Σ v = 20`, `Σ e = 12`, `G_X = G_Y = 0`) and
`CentralAt.sixteen_twenty_facet` (the node clauses).

* `g = 0` at every facet of `X` and `X°`: the sums `G_X = τ - k = 0` and `G_Y = τ(Y) - k = 0` of the
  nonnegative `g` (`toricG2_nonneg`; `toricG2_eq_zero_of_finsum`).
* Node arithmetic (`exists_eq_three`): over the ten nodes, the quantities `e + 1 - v` and `e - 1`
  sum to `2`, with `0 ≤ e + 1 - v` and `-(e + 1 - v) ≤ e - 1 ≤ 2 (e + 1 - v)` at every node. If one
  node has `e ≥ 3`, then `e = 3` there and `e = 1` at every other node. This takes the place of
  `σ = 0` and `Σ_high (e - 1) = 2`, which sixteen twenty stress does not export.
* No node has `e ≥ 3` (`false_of_unit_neighbours`): the ridge neighbours of such a facet `F` lie in
  unit nodes, so `θ(K) ≤ 0` at every ridge `K` of `F` (seven vertex moments (b),
  ridge neighbours); `Σ_K θ(K) = 2 u - v - e - g = 3 - v` forces `v = 3`, all `θ(K) = 0`, and
  all ridges with at most five vertices, and small facet edges (b) at `f₀(F) = 8` gives
  `u ≥ 4`, against `u = 3`. This covers "no full node" and `e ≤ 2`.
* Then `v ≤ 2` at every node (`v = 3` only at full facets, where `e ≥ 3`), and `Σ v = 20` over ten
  nodes gives `v = 2`: seven vertices, and `u = e ∈ {1, 2}`. A seven-vertex facet with `u ≤ 2` is a
  pyramid (small facet edges (d)).

All arithmetic is in `ℤ`. No hypothesis supplies a vertex count, a charge or a pyramid.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Integer facts over the nodes -/

section Nodes

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (v e : ι → ℤ)

/-- The pointwise node clauses used by the arithmetic: `0 ≤ v ≤ 3`, `0 ≤ e`, `v = 0 ↔ e = 0`,
`1 ≤ v ≤ 2` at `e = 1`, and `e ≥ 3` at `v = 3`. -/
private def NodeClauses (i : ι) : Prop :=
  0 ≤ v i ∧ v i ≤ 3 ∧ 0 ≤ e i ∧ (v i = 0 ↔ e i = 0) ∧ (e i = 1 → 1 ≤ v i ∧ v i ≤ 2) ∧
    (v i = 3 → 3 ≤ e i)

private theorem sum_split (f : ι → ℤ) (i j : ι) (hij : j ≠ i) :
    ∑ k, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ i),
    ← Finset.add_sum_erase _ f (Finset.mem_erase.2 ⟨hij, Finset.mem_univ j⟩), add_assoc]

omit [DecidableEq ι] in
/-- **Node arithmetic.** Ten nodes with `Σ v = 20` and `Σ e = 12`: if some node has `e ≥ 3`, then
`e = 3` there and `e = 1` at every other node. With `s = e + 1 - v` and `t = e - 1` (so
`Σ s = Σ t = 2`) one has `0 ≤ s` and `-s ≤ t ≤ 2 s` at every node. -/
private theorem exists_eq_three (hn : Fintype.card ι = 10) (hB : ∑ i, v i = 20)
    (hS : ∑ i, e i = 12) (h : ∀ i, NodeClauses v e i) {i : ι} (hi : 3 ≤ e i) :
    e i = 3 ∧ ∀ j, j ≠ i → e j = 1 := by
  classical
  have hs : ∑ k, (e k + 1 - v k) = 2 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hB, hS, Finset.sum_const,
      Finset.card_univ, hn]
    norm_num
  have ht : ∑ k, (e k - 1) = 2 := by
    simp only [Finset.sum_sub_distrib, hS, Finset.sum_const, Finset.card_univ, hn]
    norm_num
  have hj : ∀ j, j ≠ i → e j = 1 := by
    intro j hji
    by_contra hej
    rw [sum_split _ i j hji] at hs ht
    have h0 : 0 ≤ ∑ k ∈ (Finset.univ.erase i).erase j, (e k + 1 - v k) :=
      Finset.sum_nonneg fun k _ ↦ by have := h k; unfold NodeClauses at this; omega
    have h1 : ∑ k ∈ (Finset.univ.erase i).erase j, (e k - 1) ≤
        2 * ∑ k ∈ (Finset.univ.erase i).erase j, (e k + 1 - v k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ by have := h k; unfold NodeClauses at this; omega
    have h2 : -∑ k ∈ (Finset.univ.erase i).erase j, (e k + 1 - v k) ≤
        ∑ k ∈ (Finset.univ.erase i).erase j, (e k - 1) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun k _ ↦ by have := h k; unfold NodeClauses at this; omega
    have hi' := h i
    have hj' := h j
    unfold NodeClauses at hi' hj'
    omega
  refine ⟨?_, hj⟩
  have h12 : ∑ k, e k = e i + ∑ k ∈ Finset.univ.erase i, e k :=
    (Finset.add_sum_erase _ e (Finset.mem_univ i)).symm
  have h9 : ∑ k ∈ Finset.univ.erase i, e k = 9 := by
    rw [Finset.sum_congr rfl fun k hk ↦ hj k (Finset.ne_of_mem_erase hk)]
    simp [Finset.card_erase_of_mem, hn]
  omega

omit [DecidableEq ι] in
/-- If `e ≤ 2` at every node, then `v = 2` at every node (`v ≤ 2` since `v = 3` needs `e ≥ 3`,
and `Σ v = 20` over ten nodes). -/
private theorem eq_two_of_le_two (hn : Fintype.card ι = 10) (hB : ∑ i, v i = 20)
    (h : ∀ i, NodeClauses v e i) (he : ∀ i, e i ≤ 2) (i : ι) : v i = 2 := by
  have hz : ∑ k, (2 - v k) = 0 := by
    simp only [Finset.sum_sub_distrib, hB, Finset.sum_const, Finset.card_univ, hn]
    norm_num
  have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by
    have := h k; have := he k; unfold NodeClauses at *; omega).1 hz i (Finset.mem_univ i)
  omega

end Nodes

/-! ### Zero stress -/

/-- If the stresses `g ≥ 0` of the facets of a polytope sum over the antipodal pairs to `0`, then
`g = 0` at every facet. -/
private theorem toricG2_eq_zero_of_finsum {F : Type*} [AddCommGroup F] [Module ℝ F] {P : Set F}
    (hP : PolytopeSet P) (h0 : ∀ G : Face P, G.rank = 5 → 0 ≤ toricG2 (G : Set F))
    (hs : ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π = 0) {G : Face P}
    (hG : G.rank = 5) : toricG2 (G : Set F) = 0 := by
  have := hP.finite_face
  have : Finite (AntipodalPairs P 5) := Quotient.finite _
  have : Fintype (AntipodalPairs P 5) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype] at hs
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun π _ ↦ by
    induction π using Quotient.inductionOn with
    | h G => exact h0 G.val G.property)).1 hs (Quotient.mk _ ⟨G, hG⟩) (Finset.mem_univ _)

/-! ### The facets next to a facet with `e = 3` -/

section Facets

variable [FiniteDimensional ℝ E] {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X)
  (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h16 : (extremePoints ℝ X).ncard = 16)
  (h64 : fv X 2 < 64)
  (hA : ∀ F : Face X, IsFullFacet F → ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
  (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
include hX hfull hc h5 h16 h64 hA hpyr

/-- **No facet has `u = e = 3` with all facets of the other nodes of unit type.** Let `F` be a facet
with `u = e = 3` and `g = 0`, such that every facet `N ≠ ±F` has `u = 1`. At a ridge `K` of `F`, the
neighbour `N` of `F` across `K` (`CentralAt.existsUnique_ridge_neighbour`) is not `±F`
(`CentralAt.ridge_neighbour_ne_neg`), so `θ(K) ≤ 0`, and `θ(K) = 0` only if `f₀(K) ≤ 5`
(seven vertex moments (b)). As `Σ_K θ(K) = 2 u - v - e - g = 3 - v ≥ 0`, `v = 3` and every
`θ(K) = 0`: all facets of `F` have at most five vertices and `f₀(F) = 8`, so
small facet edges (b) gives `u ≥ v + 1 = 4`. -/
private theorem false_of_unit_neighbours {F : Face X} (hF : F.rank = 5)
    (hu : charge (F : Set E) = 3) (he : facetSurplus (F : Set E) = 3)
    (hg : toricG2 (F : Set E) = 0)
    (hnb : ∀ N : Face X, N.rank = 5 → (N : Set E) ≠ F → (N : Set E) ≠ -(F : Set E) →
      charge (N : Set E) = 1) : False := by
  have hFp : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF
  have hv3 := (hc.sixteen_twenty_facet hX hfull h5 h16 h64 hA hpyr hF).2.1
  have hΔ := hFp.finsum_natCard_rank_three_sub_ncard_ridges h4
  have := hFp.finite_face
  have : Fintype {S : Face (F : Set E) // S.rank = 4} := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype] at hΔ
  have hd : 2 ≤ finrank ℝ E := by omega
  have hFE : F.rank = finrank ℝ E := hF.trans h5.symm
  have hθ : ∀ S : {S : Face (F : Set E) // S.rank = 4},
      Nat.card {K : Face (S : Set E) // K.rank = 3} ≤ (extremePoints ℝ (S : Set E)).ncard ∧
        (Nat.card {K : Face (S : Set E) // K.rank = 3} = (extremePoints ℝ (S : Set E)).ncard →
          (extremePoints ℝ (S : Set E)).ncard ≤ 5) := by
    intro S
    have hR : (F.ofFace S.val).rank = 4 := S.property
    have hRF : F.ofFace S.val ≤ F := S.val.isFaceOf.isExtreme.subset
    obtain ⟨N, ⟨hN, hRN, hNF⟩, -⟩ :=
      CentralAt.existsUnique_ridge_neighbour hX hfull hd hFE (by omega) hRF
    have hN5 : N.rank = 5 := hN.trans h5
    have hNneg := hc.ridge_neighbour_ne_neg hfull hd hFE (by omega) hRF hRN
    have huN := hnb N hN5 (fun h ↦ hNF (SetLike.coe_injective h)) hNneg
    have hvN := (hc.sixteen_twenty_facet hX hfull h5 h16 h64 hA hpyr hN5).2.1
    have hNp : PolytopeSet (N : Set E) := N.isFaceOf.polytopeSet hX
    have h4N : finrank ℝ (vectorSpan ℝ (N : Set E)) = 4 :=
      N.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hN5
    exact hNp.natCard_twoFaces_le_ncard_of_charge_eq_one h4N huN hvN
      (K := ⟨F.ofFace S.val, (F.ofFace S.val).isFaceOf.of_subset N.isFaceOf hRN⟩) hR
  have hsum : ∑ S : {S : Face (F : Set E) // S.rank = 4},
      ((Nat.card {K : Face (S : Set E) // K.rank = 3} : ℤ) -
        (extremePoints ℝ (S : Set E)).ncard) = 0 := by
    have hle : ∑ S : {S : Face (F : Set E) // S.rank = 4},
        ((Nat.card {K : Face (S : Set E) // K.rank = 3} : ℤ) -
          (extremePoints ℝ (S : Set E)).ncard) ≤ 0 :=
      Finset.sum_nonpos fun S _ ↦ by have := (hθ S).1; omega
    omega
  have hz := (Finset.sum_eq_zero_iff_of_nonpos fun S _ ↦ by
    have := (hθ S).1; omega).1 hsum
  have hcap : ∀ G : Face (F : Set E), G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard ≤ 5 :=
    fun G hG ↦ (hθ ⟨G, hG⟩).2 (by have := hz ⟨G, hG⟩ (Finset.mem_univ _); omega)
  have hv : vertexSurplus (F : Set E) = 3 := by omega
  have h8 : (extremePoints ℝ (F : Set E)).ncard = 8 := by
    simp only [vertexSurplus] at hv
    omega
  have := hFp.vertexSurplus_add_one_le_charge_of_le_nine h4 hcap (by omega) (by omega)
  omega

end Facets

/-! ### The lemma -/

/-- **Sixteen twenty pyramids**: in the setting (S) of a
full-dimensional polytope `X` centred at `0` in a five-dimensional space with sixteen vertices,
twenty facets, `x(X) = 36`, `x(X°) = 24`, and no full facet of type `Δ₃ × Δ₁` or a pyramid, one has
`τ(X) = 2`; `g = 0` at every facet of `X°`; every facet `N` of `X` has seven vertices, is a
pyramid and has charge `1` or `2`; and at most two antipodal pairs of facets have charge `≥ 2`. -/
theorem CentralAt.sixteen_twenty_pyramids [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) (hm : fv X 5 = 20) (hx : excess X = 36)
    (hy : excess (polar X) = 24)
    (hA : ∀ F : Face X, IsFullFacet F → ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a) :
    toricTau X = 2 ∧
      (∀ G : Face (polar X), G.rank = 5 → toricG2 (G : Set (Module.Dual ℝ E)) = 0) ∧
      (∀ N : Face X, N.rank = 5 → (extremePoints ℝ (N : Set E)).ncard = 7 ∧
        (∃ (R : Set E) (a : E), IsPyramid (N : Set E) R a) ∧
        (charge (N : Set E) = 1 ∨ charge (N : Set E) = 2)) ∧
      Nat.card {π : AntipodalPairs X 5 // 2 ≤ pairCharge π} ≤ 2 := by
  classical
  obtain ⟨hτ, -, hH⟩ := hc.toricTau_eq_two_of_sixteen_twenty hX hfull h5 h16 hm hx hy hA hpyr
  obtain ⟨hk2, hY2, hue⟩ :=
    hc.charge_eq_facetSurplus_of_sixteen_twenty hX hfull h5 h16 hm hx hy hA hpyr
  obtain ⟨-, h58, hn, hB, hS, -, -, hGX, hGY, -⟩ :=
    hc.sixteen_twenty_ledger hX hfull h5 h16 hm hx hy
  have h64 : fv X 2 < 64 := by omega
  have hfac := fun {F : Face X} (hF : F.rank = 5) ↦
    hc.sixteen_twenty_facet hX hfull h5 h16 h64 hA hpyr hF
  refine ⟨hτ, ?_, ?_, hH⟩
  · -- `g = 0` at the facets of `X°`
    have hY := hX.polytopeSet_polar (hc.core_zero hX hfull)
    refine fun G hG ↦ toricG2_eq_zero_of_finsum hY (fun G hG ↦ ?_) (by omega) hG
    exact (G.isFaceOf.polytopeSet hY).toricG2_nonneg (by
      exact (by norm_num : 3 ≤ 4).trans
        (G.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hG).ge)
  · -- the node arithmetic
    have := hX.finite_face
    have : Finite (AntipodalPairs X 5) := Quotient.finite _
    have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
    have hn' : Fintype.card (AntipodalPairs X 5) = 10 := by
      rwa [← Nat.card_eq_fintype_card]
    rw [finsum_eq_sum_of_fintype] at hB hS
    have hcl : ∀ π : AntipodalPairs X 5, NodeClauses (pairLift vertexSurplus vertexSurplus_neg)
        (pairLift facetSurplus facetSurplus_neg) π := by
      intro π
      induction π using Quotient.inductionOn with
      | h G =>
        obtain ⟨hv0, hv3, -, he0, -, -, -, -, -, -, hvu, -, h1, -, -, h3⟩ := hfac G.property
        have hue' := hue G.val G.property
        simp only [pairLift_mk, NodeClauses]
        refine ⟨hv0, hv3, he0, by omega, fun he ↦ ?_, fun hv ↦ (h3 hv).2⟩
        obtain ⟨-, -, -, h1v, h2v⟩ := h1 (by omega)
        exact ⟨h1v, h2v⟩
    have hgX : ∀ G : Face X, G.rank = 5 → toricG2 (G : Set E) = 0 := fun G hG ↦
      toricG2_eq_zero_of_finsum hX (fun G hG ↦ (hfac hG).2.2.2.2.1) (by omega) hG
    -- no node has `e ≥ 3`
    have hle2 : ∀ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π ≤ 2 := by
      intro π
      by_contra hlt
      push Not at hlt
      obtain ⟨he3, hoth⟩ := exists_eq_three _ _ hn' (by omega) hS hcl (i := π) (by omega)
      obtain ⟨F, rfl⟩ := Quotient.exists_rep π
      simp only [pairLift_mk] at he3
      refine false_of_unit_neighbours hX hfull hc h5 h16 h64 hA hpyr F.property
        ((hue F.val F.property).trans he3) he3 (hgX F.val F.property) fun N hN hNF hNneg ↦ ?_
      have hne : (Quotient.mk (antipodalSetoid X 5) ⟨N, hN⟩ : AntipodalPairs X 5) ≠
          Quotient.mk _ F := fun h ↦ by
        rcases Quotient.exact h with h | h
        · exact hNF h.symm
        · exact hNneg (by rw [h, neg_neg])
      have := hoth _ hne
      simp only [pairLift_mk] at this
      exact (hue N hN).trans this
    have hv2 := eq_two_of_le_two _ _ hn' (by omega) hcl hle2
    intro N hN
    have hv := hv2 (Quotient.mk _ ⟨N, hN⟩)
    have he := hle2 (Quotient.mk _ ⟨N, hN⟩)
    have hcl' := hcl (Quotient.mk _ ⟨N, hN⟩)
    simp only [pairLift_mk, NodeClauses] at hv he hcl'
    have hu := hue N hN
    have hNp : PolytopeSet (N : Set E) := N.isFaceOf.polytopeSet hX
    have h4 : finrank ℝ (vectorSpan ℝ (N : Set E)) = 4 :=
      N.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hN
    have h7 : (extremePoints ℝ (N : Set E)).ncard = 7 := by
      simp only [vertexSurplus] at hv
      omega
    refine ⟨h7, ?_, by omega⟩
    by_contra hp
    push Not at hp
    have := hNp.three_le_charge_of_seven h4 h7 hp
    omega

end KalaiD5
