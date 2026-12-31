/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.LowDimEuler
public import LeanPool.KalaiD5.Geometry.VertexFigureSections
public import LeanPool.KalaiD5.Geometry.VertexStar

/-!
# Minimum vertex degree and four-polytope counts

Write `f_i(X) = Nat.card {K : Face X // K.rank = i + 1}` and `d = finrank ℝ (vectorSpan ℝ X)`.
* `PolytopeSet.finrank_le_natCard_edges_mem`: every vertex lies in at least `d` edges (faces of
  rank `2`). The edges at `v` inject from the neighbours of `v`, which are in bijection with the
  vertices of the vertex figure `X ∩ {g = δ}` (`extremePoints_inter_hyperplane`,
  `injOn_lineMap_cut`); that figure has dimension `d - 1` and so at least `d` vertices.
* `PolytopeSet.finsum_natCard_edges_mem`: double count of the pairs (vertex, edge through it),
  since an edge has exactly two vertices (`IsFaceOf.extremePoints_eq`, `Face.rank_eq_two_iff`).
* `PolytopeSet.finrank_mul_ncard_le_two_mul_natCard`: `d f_0 ≤ 2 f_1`.
* `PolytopeSet.two_mul_natCard_eq_iff`: equality iff every vertex lies in exactly `d` edges.
* `PolytopeSet.faceCount_eq_of_finrank_eq_four`: `s(X) = 1 + 2 f_1 + 2 f_3` for a four-polytope.
* `PolytopeSet.le_faceCount_of_finrank_eq_four`: `s(X) ≥ 1 + 4 f_0 + 2 f_3` for a four-polytope.

Everything is general: no topology, and dimension enters only through the stated hypotheses.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-! ### The degree of a vertex -/

/-- A vertex `v` of a polytope lies in at least `d = dim X` edges, counted as faces of rank `2`. -/
theorem finrank_le_natCard_edges_mem (hX : PolytopeSet X) {v : E}
    (hv : v ∈ Set.extremePoints ℝ X) :
    Module.finrank ℝ (vectorSpan ℝ X) ≤ Nat.card {K : Face X // K.rank = 2 ∧ v ∈ (K : Set E)} := by
  have hfin := hX.finite_face
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ (vectorSpan ℝ X)) with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  obtain ⟨g, δ, hδ, hW⟩ := hX.exists_cutting_functional hv
  have hXv : X ≠ {v} := by
    rintro rfl
    rw [vectorSpan_singleton, finrank_bot] at hpos
    exact lt_irrefl _ hpos
  have hne : (X ∩ {x | g x = δ}).Nonempty := (hX.inter_hyperplane_nonempty_iff hv hδ hW).2 hXv
  have hpoly := hX.polytopeSet_inter_hyperplane hv hδ hW
  have hdim := hX.finrank_vectorSpan_inter_hyperplane_add_one hv hδ hW hne
  have hcard := hpoly.finrank_vectorSpan_add_one_le_ncard hne
  rw [hX.extremePoints_inter_hyperplane hv hδ hW,
    (injOn_lineMap_cut hδ hW).ncard_image] at hcard
  -- the edges `[v, w]` at `v` inject into the faces of rank `2` through `v`
  let f : {w | IsEdge X v w} → {K : Face X // K.rank = 2 ∧ v ∈ (K : Set E)} := fun w ↦
    ⟨⟨segment ℝ v w, (isEdge_iff_isFaceOf_segment.1 w.property).2⟩,
      (Face.rank_eq_two_iff_of_coe_eq_segment _ rfl).2 (isEdge_iff_isFaceOf_segment.1 w.property).1,
      left_mem_segment ℝ v w⟩
  have hf : Function.Injective f := by
    intro w w' h
    have hseg : segment ℝ v w = segment ℝ v w' :=
      congrArg (fun K : {K : Face X // K.rank = 2 ∧ v ∈ (K : Set E)} ↦ (K.val : Set E)) h
    obtain ⟨hvw, hface⟩ := isEdge_iff_isFaceOf_segment.1 w.property
    have hvw' := (isEdge_iff_isFaceOf_segment.1 w'.property).1
    have hw : (w : E) ∈ Set.extremePoints ℝ (segment ℝ v w') := by
      rw [← hseg, extremePoints_segment]; exact mem_insert_of_mem _ rfl
    rw [extremePoints_segment, mem_insert_iff, mem_singleton_iff] at hw
    exact Subtype.ext (hw.resolve_left hvw.symm)
  have hN : (Set.ncard {w | IsEdge X v w}) ≤
      Nat.card {K : Face X // K.rank = 2 ∧ v ∈ (K : Set E)} := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective f hf
  omega

/-- The vertices of `X` in a face of rank `2` are exactly two. -/
private theorem ncard_extremePoints_inter_edge (hX : PolytopeSet X) {K : Face X} (hK : K.rank = 2) :
    (Set.extremePoints ℝ X ∩ (K : Set E)).ncard = 2 := by
  obtain ⟨v, hv, w, hw, hvw, hG⟩ := (Face.rank_eq_two_iff hX K).1 hK
  have : Set.extremePoints ℝ X ∩ (K : Set E) = {v, w} := by
    have h : Set.extremePoints ℝ (K : Set E) = (K : Set E) ∩ Set.extremePoints ℝ X :=
      K.isFaceOf.extremePoints_eq
    rw [inter_comm, ← h, hG, extremePoints_segment]
  rw [this, Set.ncard_pair hvw]

/-- **Double count** of the pairs (vertex, edge through it): `∑_v deg v = 2 f_1`. -/
theorem sum_natCard_edges_mem (hX : PolytopeSet X) :
    ∑ v ∈ hX.extremePoints_finite.toFinset,
        Nat.card {K : Face X // K.rank = 2 ∧ v ∈ (K : Set E)} =
      2 * Nat.card {K : Face X // K.rank = 2} := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite (Face X)
  set V := hX.extremePoints_finite.toFinset with hV
  let T2 : Finset (Face X) := Finset.univ.filter fun K ↦ K.rank = 2
  have hT2 : Nat.card {K : Face X // K.rank = 2} = T2.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hdeg : ∀ v ∈ V, Nat.card {K : Face X // K.rank = 2 ∧ v ∈ (K : Set E)} =
      (T2.filter fun K : Face X ↦ v ∈ (K : Set E)).card := fun v _ ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine congrArg Finset.card (Finset.ext fun K ↦ ?_)
    simp [T2]
  have hedge : ∀ K ∈ T2, (V.filter fun v ↦ v ∈ (K : Set E)).card = 2 := fun K hK ↦ by
    have := hX.ncard_extremePoints_inter_edge (Finset.mem_filter.1 hK).2
    rw [← this, ← Set.ncard_coe_finset]
    congr 1
    ext v
    simp [V, and_comm]
  calc ∑ v ∈ V, Nat.card {K : Face X // K.rank = 2 ∧ v ∈ (K : Set E)}
      = ∑ v ∈ V, (T2.filter fun K : Face X ↦ v ∈ (K : Set E)).card := Finset.sum_congr rfl hdeg
    _ = ∑ K ∈ T2, (V.filter fun v ↦ v ∈ (K : Set E)).card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (fun (v : E) (K : Face X) ↦ v ∈ (K : Set E))
    _ = 2 * Nat.card {K : Face X // K.rank = 2} := by
        rw [Finset.sum_congr rfl hedge, Finset.sum_const, hT2, smul_eq_mul, mul_comm]

/-- **Minimum vertex degree**: `d f_0 ≤ 2 f_1`, where `f_1` is
the number of faces of rank `2`. -/
theorem finrank_mul_ncard_le_two_mul_natCard (hX : PolytopeSet X) :
    Module.finrank ℝ (vectorSpan ℝ X) * (Set.extremePoints ℝ X).ncard ≤
      2 * Nat.card {K : Face X // K.rank = 2} := by
  rw [← hX.sum_natCard_edges_mem, Set.ncard_eq_toFinset_card _ hX.extremePoints_finite,
    mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun v hv ↦
    hX.finrank_le_natCard_edges_mem (hX.extremePoints_finite.mem_toFinset.1 hv)

/-- **The simple case**: `2 f_1 = d f_0` iff every vertex lies
in exactly `d` edges. -/
theorem two_mul_natCard_eq_iff (hX : PolytopeSet X) :
    2 * Nat.card {K : Face X // K.rank = 2} =
        Module.finrank ℝ (vectorSpan ℝ X) * (Set.extremePoints ℝ X).ncard ↔
      ∀ v ∈ Set.extremePoints ℝ X,
        Nat.card {K : Face X // K.rank = 2 ∧ v ∈ (K : Set E)} =
          Module.finrank ℝ (vectorSpan ℝ X) := by
  rw [← hX.sum_natCard_edges_mem, Set.ncard_eq_toFinset_card _ hX.extremePoints_finite,
    mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  rw [eq_comm, Finset.sum_eq_sum_iff_of_le fun v hv ↦
    hX.finrank_le_natCard_edges_mem (hX.extremePoints_finite.mem_toFinset.1 hv)]
  simp only [Set.Finite.mem_toFinset, eq_comm]

/-! ### Four-polytopes -/

/-- The nonempty faces are those of rank `1` to `5`, for a four-polytope. -/
private theorem faceCount_eq_sum_natCard_rank (hX : PolytopeSet X)
    (h : Module.finrank ℝ (vectorSpan ℝ X) = 4) :
    faceCount X = ∑ k ∈ Finset.Icc 1 5, Nat.card {K : Face X // K.rank = k} := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite (Face X)
  have hcard : ∀ k, Nat.card {K : Face X // K.rank = k} =
      (Finset.univ.filter fun K : Face X ↦ K.rank = k).card := fun k ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hne : ∀ K : Face X, (K : Set E).Nonempty ↔ K.rank ≠ 0 := fun K ↦ by
    rw [Ne, Face.rank_eq_zero_iff, ← Ne, ← ne_empty_iff_nonempty]
  have h1 : faceCount X = (Finset.univ.filter fun K : Face X ↦ K.rank ≠ 0).card := by
    rw [faceCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [hne]
  rw [h1, Finset.card_eq_sum_card_fiberwise (f := Face.rank) (t := Finset.Icc 1 5)]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hcard, Finset.filter_filter]
    congr 1
    ext K
    have := (Finset.mem_Icc.1 hk).1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro K hK
    have := Face.rank_le hX K
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hK ⊢
    rw [Finset.mem_Icc]
    omega

/-- **Four-polytopes**: `s(X) = 1 + 2 f_1 + 2 f_3`. This
follows from Euler's relation `f_0 - f_1 + f_2 - f_3 = 0` (`euler_four`) and the decomposition of
the nonempty faces by rank `1` to `5`, with exactly one face of rank `5`. -/
theorem faceCount_eq_of_finrank_eq_four (hX : PolytopeSet X)
    (h : Module.finrank ℝ (vectorSpan ℝ X) = 4) :
    (faceCount X : ℤ) = 1 + 2 * Nat.card {K : Face X // K.rank = 2} +
      2 * Nat.card {K : Face X // K.rank = 4} := by
  have hne : X.Nonempty :=
    ne_empty_iff_nonempty.1 fun h0 ↦ by
      rw [h0, vectorSpan_empty, finrank_bot] at h; exact absurd h (by norm_num)
  have h5 : Nat.card {K : Face X // K.rank = 5} = 1 := natCard_rank_eq_finrank_add_one hX hne h
  have hE := hX.euler_four h
  rw [hX.faceCount_eq_sum_natCard_rank h]
  rw [show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide]
  simp [Finset.sum_insert, h5]
  linarith

/-- **Four-polytopes, degree bound**: `s(X) ≥ 1 + 4 f_0 + 2 f_3` for a
four-polytope, from `s(X) = 1 + 2 f_1 + 2 f_3` (`faceCount_eq_of_finrank_eq_four`) and
`2 f_1 ≥ 4 f_0` (`finrank_mul_ncard_le_two_mul_natCard`). -/
theorem le_faceCount_of_finrank_eq_four (hX : PolytopeSet X)
    (h : Module.finrank ℝ (vectorSpan ℝ X) = 4) :
    1 + 4 * ((Set.extremePoints ℝ X).ncard : ℤ) + 2 * (Nat.card {K : Face X // K.rank = 4} : ℤ) ≤
      faceCount X := by
  have hdeg := hX.finrank_mul_ncard_le_two_mul_natCard
  rw [h] at hdeg
  rw [hX.faceCount_eq_of_finrank_eq_four h]
  have : (4 * (Set.extremePoints ℝ X).ncard : ℤ) ≤ 2 * Nat.card {K : Face X // K.rank = 2} := by
    exact_mod_cast hdeg
  linarith

end PolytopeSet

end KalaiD5
