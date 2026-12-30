/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.FlagFibres
public import LeanPool.KalaiD5.Counting.VertexDegree
public import LeanPool.KalaiD5.Geometry.FaceCovers

/-!
# Ridge pairs and the vertex degree bound

Write `deg v = Nat.card {K : Face X // K.rank = 2 ∧ v ∈ (K : Set E)}` for the number of edges at a
vertex `v`, written inline as in `PolytopeSet.finrank_le_natCard_edges_mem`.
* `PolytopeSet.natCard_ridges_le_choose`: if `finrank ℝ (vectorSpan ℝ X) = k + 2`, the faces of
  rank `k + 1` (ridges) number at most `C(f, 2)`, with `f` the number of facets (rank `k + 2`).
  A ridge lies in exactly two facets (`natCard_facets_ge_ridge`) and is their intersection
  (`Face.coe_inter_eq_of_rank_eq_add_one`), so ridges inject into the `2`-element sets of facets.
* `PolytopeSet.natCard_edges_mem_eq_ncard_isEdge`: the edges at a vertex `v` are in bijection with
  the vertices `w` with `IsEdge X v w`.
* `PolytopeSet.natCard_edges_mem_add_one_le`: `deg v + 1 ≤ f_0`.
* `PolytopeSet.natCard_edges_mem_add_one_eq_iff`: equality iff `v` is adjacent to every other
  vertex.

Everything is general: no topology, no dimension beyond the stated hypotheses.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-! ### Ridge pairs -/

/-- If `X` has dimension `k + 2`, there are at most `C(f, 2)` ridges, where
`f` is the number of facets. A ridge lies in exactly two facets and is their intersection. -/
theorem natCard_ridges_le_choose (hX : PolytopeSet X)
    {k : ℕ} (hd : Module.finrank ℝ (vectorSpan ℝ X) = k + 2) :
    Nat.card {R : Face X // R.rank = k + 1} ≤
      (Nat.card {F : Face X // F.rank = k + 2}).choose 2 := by
  classical
  have hfin := hX.finite_face
  have := Fintype.ofFinite {F : Face X // F.rank = k + 2}
  have := Fintype.ofFinite {R : Face X // R.rank = k + 1}
  let S : {R : Face X // R.rank = k + 1} → Finset {F : Face X // F.rank = k + 2} := fun R ↦
    Finset.univ.filter fun F ↦ R.val ≤ F.val
  have hS : ∀ R, (S R).card = 2 := fun R ↦ by
    have h := hX.natCard_facets_ge_ridge hd R.val R.property
    rw [← Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter
      (fun F : Face X ↦ F.rank = k + 2) (fun F ↦ R.val ≤ F)).trans
      (Equiv.subtypeEquivRight fun F ↦ and_comm)), Nat.card_eq_fintype_card,
      Fintype.card_subtype] at h
    exact h
  have hinj : Function.Injective S := by
    intro R R' h
    have hmem : ∀ F : {F : Face X // F.rank = k + 2}, R.val ≤ F.val ↔ R'.val ≤ F.val := fun F ↦ by
      have := congrArg (F ∈ ·) h
      simpa [S] using this
    obtain ⟨F₁, F₂, hne, hS2⟩ := Finset.card_eq_two.1 (hS R)
    have h1 : F₁ ∈ S R := by rw [hS2]; simp
    have h2 : F₂ ∈ S R := by rw [hS2]; simp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hne' : F₁.val ≠ F₂.val := fun h ↦ hne (Subtype.ext h)
    have e := Face.coe_inter_eq_of_rank_eq_add_one hX h1 h2 (by rw [R.property, F₁.property])
      (by rw [R.property, F₂.property]) hne'
    have e' := Face.coe_inter_eq_of_rank_eq_add_one hX ((hmem F₁).1 h1) ((hmem F₂).1 h2)
      (by rw [R'.property, F₁.property]) (by rw [R'.property, F₂.property]) hne'
    exact Subtype.ext (SetLike.coe_injective (e.symm.trans e'))
  calc Nat.card {R : Face X // R.rank = k + 1}
      = Fintype.card {R : Face X // R.rank = k + 1} := Nat.card_eq_fintype_card
    _ ≤ (Finset.powersetCard 2 (Finset.univ : Finset {F : Face X // F.rank = k + 2})).card := by
        refine Finset.card_le_card_of_injOn S (fun R _ ↦ ?_) hinj.injOn
        rw [Finset.mem_coe, Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, hS R⟩
    _ = (Nat.card {F : Face X // F.rank = k + 2}).choose 2 := by
        rw [Finset.card_powersetCard, Finset.card_univ, Nat.card_eq_fintype_card]

/-! ### The vertex degree bound -/

/-- The edges through a vertex `v` correspond to the neighbours `w` of `v`: the faces of rank `2`
through `v` are the segments `[v, w]` with `IsEdge X v w`. -/
theorem natCard_edges_mem_eq_ncard_isEdge (hX : PolytopeSet X) {v : E}
    (hv : v ∈ extremePoints ℝ X) :
    Nat.card {K : Face X // K.rank = 2 ∧ v ∈ (K : Set E)} = {w | IsEdge X v w}.ncard := by
  rw [← Nat.card_coe_set_eq]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun w : {w | IsEdge X v w} ↦ (⟨⟨segment ℝ v w, (isEdge_iff_isFaceOf_segment.1 w.property).2⟩,
      (Face.rank_eq_two_iff_of_coe_eq_segment _ rfl).2 (isEdge_iff_isFaceOf_segment.1 w.property).1,
      left_mem_segment ℝ v w⟩ : {K : Face X // K.rank = 2 ∧ v ∈ (K : Set E)})) ⟨?_, ?_⟩)
  · intro w w' h
    have hseg : segment ℝ v w = segment ℝ v w' :=
      congrArg (fun K : {K : Face X // K.rank = 2 ∧ v ∈ (K : Set E)} ↦ (K.val : Set E)) h
    obtain ⟨hvw, -⟩ := isEdge_iff_isFaceOf_segment.1 w.property
    have hw : (w : E) ∈ extremePoints ℝ (segment ℝ v w') := by
      rw [← hseg, extremePoints_segment]; exact mem_insert_of_mem _ rfl
    rw [extremePoints_segment, mem_insert_iff, mem_singleton_iff] at hw
    exact Subtype.ext (hw.resolve_left hvw.symm)
  · rintro ⟨K, hK, hvK⟩
    obtain ⟨a, -, b, -, hab, hG⟩ := (Face.rank_eq_two_iff hX K).1 hK
    have hv' : v ∈ extremePoints ℝ (K : Set E) := by
      have h : extremePoints ℝ (K : Set E) = (K : Set E) ∩ extremePoints ℝ X :=
        K.isFaceOf.extremePoints_eq
      rw [h]; exact ⟨hvK, hv⟩
    rw [hG, extremePoints_segment, mem_insert_iff, mem_singleton_iff] at hv'
    rcases hv' with rfl | rfl
    · refine ⟨⟨b, ⟨K, hK, hG⟩⟩, Subtype.ext ?_⟩
      exact SetLike.coe_injective hG.symm
    · refine ⟨⟨a, ⟨K, hK, hG.trans (segment_symm ℝ a v)⟩⟩, Subtype.ext ?_⟩
      exact SetLike.coe_injective (hG.trans (segment_symm ℝ a v)).symm

/-- The neighbours of a vertex `v` are vertices other than `v`. -/
private theorem isEdge_subset_diff {v : E} :
    {w | IsEdge X v w} ⊆ extremePoints ℝ X \ {v} := fun _ hw ↦
  ⟨hw.mem_extremePoints_right, fun h ↦ (isEdge_iff_isFaceOf_segment.1 hw).1 h.symm⟩

/-- A vertex `v` lies in at most `f_0 - 1` edges. -/
theorem natCard_edges_mem_add_one_le (hX : PolytopeSet X) {v : E}
    (hv : v ∈ extremePoints ℝ X) :
    Nat.card {K : Face X // K.rank = 2 ∧ v ∈ (K : Set E)} + 1 ≤ (extremePoints ℝ X).ncard := by
  rw [hX.natCard_edges_mem_eq_ncard_isEdge hv]
  have h := Set.ncard_le_ncard (isEdge_subset_diff (X := X) (v := v))
    hX.extremePoints_finite.sdiff
  rw [Set.ncard_sdiff_singleton_of_mem hv] at h
  have : 0 < (extremePoints ℝ X).ncard :=
    (Set.ncard_pos hX.extremePoints_finite).2 ⟨v, hv⟩
  omega

/-- **Equality**: `deg v + 1 = f_0` iff `v` is adjacent to every other
vertex. -/
theorem natCard_edges_mem_add_one_eq_iff (hX : PolytopeSet X) {v : E}
    (hv : v ∈ extremePoints ℝ X) :
    Nat.card {K : Face X // K.rank = 2 ∧ v ∈ (K : Set E)} + 1 = (extremePoints ℝ X).ncard ↔
      ∀ w ∈ extremePoints ℝ X, w ≠ v → IsEdge X v w := by
  rw [hX.natCard_edges_mem_eq_ncard_isEdge hv]
  have hfin : (extremePoints ℝ X \ {v}).Finite := hX.extremePoints_finite.sdiff
  have hc := Set.ncard_sdiff_singleton_of_mem hv
  have hpos : 0 < (extremePoints ℝ X).ncard :=
    (Set.ncard_pos hX.extremePoints_finite).2 ⟨v, hv⟩
  have key : {w | IsEdge X v w}.ncard = (extremePoints ℝ X \ {v}).ncard ↔
      {w | IsEdge X v w} = extremePoints ℝ X \ {v} :=
    ⟨fun h ↦ Set.eq_of_subset_of_ncard_le isEdge_subset_diff h.ge hfin,
      fun h ↦ by rw [h]⟩
  rw [show ({w | IsEdge X v w}.ncard + 1 = (extremePoints ℝ X).ncard) ↔
      ({w | IsEdge X v w}.ncard = (extremePoints ℝ X \ {v}).ncard) by omega, key]
  constructor
  · intro h w hw hwv
    have : w ∈ extremePoints ℝ X \ {v} := ⟨hw, hwv⟩
    rw [← h] at this
    exact this
  · intro h
    refine Set.Subset.antisymm isEdge_subset_diff fun w hw ↦ ?_
    exact h w hw.1 hw.2

end PolytopeSet

end KalaiD5
