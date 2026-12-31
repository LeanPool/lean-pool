/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.ApexEdges
public import LeanPool.KalaiD5.LocalGeometry.CoverMoment
public import LeanPool.KalaiD5.LocalGeometry.EdgeDefect
public import LeanPool.KalaiD5.LocalGeometry.StressPrices
public import LeanPool.KalaiD5.Rigidity.Induced

/-!
# Capped four-polytopes are charged

Let `X` be a polytope of dimension `4` with a facet `Y` (a face of rank `4`) with five vertices
that contains a face `Q` with four vertices; for instance the mate of a capped square of a prism
of `X`. Write `V(K)` for `extremePoints ℝ (K : Set E)`, `deg w` for the number of edges of `X`
through a vertex `w`, `deg_K w` for that of a face `K ∋ w`, and `α_w = deg w - 4`, `β_w` for the
degree and facet excesses (`degreeExcess`, `facetExcess`).
* The apex (`exists_apex_of_capped`): `V(Y) ∩ Q = V(Q)`, so `V(Y) \ Q = {a}`, and `[a, w]` is an
  edge of `Y` for each `w ∈ V(Q)` (`isEdge_of_diff_eq_singleton`); so
  `deg_Y a ≥ 4`.
* the apex degree lemma (`one_le_degreeExcess_of_facet`): a vertex `q` with `deg_G q ≥ 4` in some
  facet
  `G` has `α_q ≥ 1`. Otherwise `α_q = 0` (`degreeExcess_nonneg`), so `β_q = 0`
  (`facetExcess_eq_zero_of_degreeExcess_eq_zero`), and
  `∑_{G' ∋ q} (deg_{G'} q - 3) = 2 α_q - β_q = 0` (`finsum_natCard_edges_mem_facets_sub_three`);
  but every term is `≥ 0` (a vertex of the `3`-polytope `G'` has degree at least `3`,
  `finrank_le_natCard_edges_mem`) and the term of `G` is `≥ 1`.
* `PolytopeSet.one_le_charge_of_capped`: `2 u = ∑_w α_w` over the vertices of `X`
  (`finsum_degree_sub_four_eq_two_mul_charge`), every term is
  `≥ 0` (`degreeExcess_nonneg`) and the term at `a` is `≥ 1`; so `2 u ≥ 1` and `u ≥ 1`.
* `PolytopeSet.toricG2_add_one_le_charge_of_capped`: if moreover `f₀(X) ≤ 9`, then `g ≤ u - 1`
  (`toricG2_le_charge_sub_one_of_nine`).

No rank hypothesis on `Q` is taken: `Q ≠ Y`, as their vertex numbers differ, and that is all the
apex step uses. Clause (a) of the packet charge theorem is
`PolytopeSet.eq_of_prism_of_capped` and is not restated.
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

/-- **The apex of a capped face**: if `Q ≤ Y` are faces of `X` with four and five vertices, the
vertex `a` of `Y` outside `Q` is a vertex of `X` that lies in at least four edges of `Y`. -/
private theorem exists_apex_of_capped (hX : PolytopeSet X) {Q Y : Face X}
    (hQ4 : (extremePoints ℝ (Q : Set E)).ncard = 4) (hQY : Q ≤ Y)
    (hY5 : (extremePoints ℝ (Y : Set E)).ncard = 5) :
    ∃ a ∈ extremePoints ℝ X, a ∈ (Y : Set E) ∧
      4 ≤ Nat.card {K : Face (Y : Set E) // K.rank = 2 ∧ a ∈ (K : Set E)} := by
  have hYP : PolytopeSet (Y : Set E) := Y.isFaceOf.polytopeSet hX
  have hQY' : (Q : Set E) ⊆ Y := SetLike.coe_subset_coe.2 hQY
  have hVQ : extremePoints ℝ (Y : Set E) ∩ (Q : Set E) = extremePoints ℝ (Q : Set E) := by
    ext v
    rw [mem_inter_iff, mem_extremePoints_face, mem_extremePoints_face]
    exact ⟨fun ⟨⟨_, hv⟩, hvQ⟩ ↦ ⟨hvQ, hv⟩, fun ⟨hvQ, hv⟩ ↦ ⟨⟨hQY' hvQ, hv⟩, hvQ⟩⟩
  have h := ncard_inter_add_ncard_sdiff_eq_ncard (extremePoints ℝ (Y : Set E)) (Q : Set E)
    hYP.extremePoints_finite
  rw [hVQ, hQ4, hY5] at h
  obtain ⟨a, ha⟩ := ncard_eq_one.1
    (show (extremePoints ℝ (Y : Set E) \ (Q : Set E)).ncard = 1 by omega)
  have ha' : a ∈ extremePoints ℝ (Y : Set E) \ (Q : Set E) := by rw [ha]; rfl
  obtain ⟨haY, haX⟩ := mem_extremePoints_face.1 ha'.1
  -- the edges `[a, b]` of `Y`, `b ∈ V(Q)`
  have hedge : ∀ b ∈ extremePoints ℝ (Q : Set E), IsEdge (Y : Set E) a b := fun b hb ↦
    isEdge_of_diff_eq_singleton hYP ⟨Q, Q.isFaceOf.of_subset Y.isFaceOf hQY'⟩ ha hb
  refine ⟨a, haX, haY, ?_⟩
  rw [hYP.natCard_edges_mem_eq_ncard_isEdge ha'.1, ← hQ4]
  exact ncard_le_ncard hedge (hYP.extremePoints_finite.subset fun z hz ↦
    IsEdge.mem_extremePoints_right hz)

/-- **The apex degree lemma**: in a polytope `X` of dimension `4`, a vertex `q` that lies in at
least
four edges of some facet `G` has degree excess `α_q ≥ 1`, that is `deg q ≥ 5`. -/
private theorem one_le_degreeExcess_of_facet (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {q : E} (hq : q ∈ extremePoints ℝ X) {G : Face X}
    (hG : G.rank = 4) (hqG : q ∈ (G : Set E))
    (hdeg : 4 ≤ Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ q ∈ (K : Set E)}) :
    1 ≤ degreeExcess X q := by
  have hα0 := hX.degreeExcess_nonneg h4 hq
  by_contra hlt
  have hα : degreeExcess X q = 0 := by omega
  have hsum := hX.finsum_natCard_edges_mem_facets_sub_three h4 hq
  rw [hα, hX.facetExcess_eq_zero_of_degreeExcess_eq_zero h4 hq hα] at hsum
  have := hX.finite_face
  have := Fintype.ofFinite {G : Face X // G.rank = 4 ∧ q ∈ (G : Set E)}
  rw [finsum_eq_sum_of_fintype] at hsum
  -- every facet `G' ∋ q` has `deg_{G'} q ≥ 3`
  have hnn : ∀ G' : {G : Face X // G.rank = 4 ∧ q ∈ (G : Set E)},
      0 ≤ (Nat.card {K : Face (G'.val : Set E) // K.rank = 2 ∧ q ∈ (K : Set E)} : ℤ) - 3 := by
    intro G'
    have hG'P : PolytopeSet (G'.val : Set E) := G'.val.isFaceOf.polytopeSet hX
    have h := hG'P.finrank_le_natCard_edges_mem (mem_extremePoints_face.2 ⟨G'.property.2, hq⟩)
    rw [G'.val.finrank_vectorSpan_of_rank_eq_add_one (k := 3) G'.property.1] at h
    omega
  have h1 := Finset.single_le_sum (fun G' _ ↦ hnn G')
    (Finset.mem_univ (⟨G, hG, hqG⟩ : {G : Face X // G.rank = 4 ∧ q ∈ (G : Set E)}))
  simp only at h1
  omega

/-- **Part (b)**, first sentence: a polytope `X` of dimension `4` with a facet `Y`
with five vertices that contains a face `Q` with four vertices has charge `u(X) ≥ 1`. The vertex
`a` of `Y` outside `Q` has `deg a ≥ 5`, and `2 u = ∑_w (deg w - 4)` with
nonnegative terms. -/
theorem one_le_charge_of_capped (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {Q Y : Face X}
    (hQ4 : (extremePoints ℝ (Q : Set E)).ncard = 4) (hY : Y.rank = 4) (hQY : Q ≤ Y)
    (hY5 : (extremePoints ℝ (Y : Set E)).ncard = 5) : 1 ≤ charge X := by
  obtain ⟨a, haX, haY, hdeg⟩ := exists_apex_of_capped hX hQ4 hQY hY5
  have ha := one_le_degreeExcess_of_facet hX h4 haX hY haY hdeg
  have hsum := hX.finsum_degree_sub_four_eq_two_mul_charge h4
  have h1 := Finset.single_le_sum
    (f := fun w ↦ (Nat.card {G : Face X // G.rank = 2 ∧ w ∈ (G : Set E)} : ℤ) - 4)
    (fun w hw ↦ hX.degreeExcess_nonneg h4 ((Finite.mem_toFinset _).1 hw))
    ((Finite.mem_toFinset hX.extremePoints_finite).2 haX)
  unfold degreeExcess at ha
  omega

/-- **Part (b)**, second sentence: if moreover `f₀(X) ≤ 9`, then `1 + g(X) ≤ u(X)`,
by the charged price `g ≤ u - 1` of the stress prices theorem. -/
theorem toricG2_add_one_le_charge_of_capped (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h9 : vertexSurplus X ≤ 4) {Q Y : Face X}
    (hQ4 : (extremePoints ℝ (Q : Set E)).ncard = 4) (hY : Y.rank = 4) (hQY : Q ≤ Y)
    (hY5 : (extremePoints ℝ (Y : Set E)).ncard = 5) : toricG2 X + 1 ≤ charge X := by
  have hu := hX.one_le_charge_of_capped h4 hQ4 hY hQY hY5
  have := hX.toricG2_le_charge_sub_one_of_nine h4 h9 (by omega)
  omega

end PolytopeSet

end KalaiD5
