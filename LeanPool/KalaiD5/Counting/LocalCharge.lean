/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.Slack
public import LeanPool.KalaiD5.Counting.VertexDegree
public import LeanPool.KalaiD5.Rigidity.StressDimension

/-!
# The charge bound for four-polytopes

Write `f_k(X) = Nat.card {K : Face X // K.rank = k + 1}` and, for a four-polytope `X`,
`Δ₂(X) = ∑ᶠ C : {C : Face X // C.rank = 3}, (f_0(C) - 3)`. All arithmetic is in `ℤ`.
* `PolytopeSet.natCard_twoFaces_mem_le`: the planar bound `f₁ ≤ 3 f₀ - 6` of the three-dimensional
  vertex figure `[{v}, X]` (`PolytopeSet.exists_orderIso_Icc`, rank shift one), in the form: a
  vertex `v` of a four-polytope lies in at most `3 e_v - 6` faces of rank `3`, where `e_v` is its
  number of edges. It uses `edges_add_finsum_excess_twoFaces` and
  `three_le_ncard_extremePoints_twoFace` for the figure.
* `PolytopeSet.finsum_ncard_extremePoints_twoFaces_le`: summing over the vertices, with
  `∑_v e_v = 2 f_1` (`sum_natCard_edges_mem`, the double count of `natCard_flag_vertex_edge`),
  `∑_C f_0(C) ≤ 6 f_1 - 6 f_0`.
* `PolytopeSet.finsum_excess_twoFaces_le_of_finrank_eq_four`: `Δ₂ ≤ 3 (f_1 - f_0 - f_3)`, with
  Euler's relation `euler_four`.
* `PolytopeSet.toricG2_le_of_finrank_eq_four`: the charge bound
  `g₂^tor(X) ≤ 4 f_1 - 7 f_0 - 3 f_3 + 10`. Writing `v = f_0 - 5`, `u = f_1 - 2 f_0`,
  `e = f_3 - 5`, the bound reads `3 e + g ≤ v + 4 u`.

No hypothesis beyond polytopality and `finrank ℝ (vectorSpan ℝ X) = 4` is used, and no stress or
rigidity input. (The planar bound needs the dimension: a point has no `2`-faces and one vertex.)
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-! ### The vertex figure of a vertex -/

/-- **The vertex figure as an interval**: for a
vertex `v` of a polytope `X` of dimension `d ≥ 1` there is a polytope `Y` of dimension `d - 1`
whose faces of rank `k` correspond to the faces of `X` of rank `k + 1` through `v`. -/
theorem exists_vertexFigure_card (hX : PolytopeSet X) {v : E} (hv : v ∈ Set.extremePoints ℝ X)
    {d : ℕ} (hd : Module.finrank ℝ (vectorSpan ℝ X) = d + 1) :
    ∃ Y : Set E, PolytopeSet Y ∧ Module.finrank ℝ (vectorSpan ℝ Y) = d ∧
      ∀ k : ℕ, Nat.card {K : Face X // K.rank = k + 1 ∧ v ∈ (K : Set E)} =
        Nat.card {H : Face Y // H.rank = k} := by
  let top : Face X := ⟨X, IsFaceOf.self hX.convex⟩
  let vf : Face X := ⟨{v}, convex_singleton _, isExtreme_singleton.2 hv⟩
  have hvX : v ∈ X := extremePoints_subset hv
  have hvf : vf ≤ top := singleton_subset_iff.2 hvX
  have hvfne : (vf : Set E).Nonempty := ⟨v, rfl⟩
  have hPne : X.Nonempty := ⟨v, hvX⟩
  have hvfrk : vf.rank = 1 := by
    have := Face.rank_eq_finrank_vectorSpan_add_one vf hvfne
    change vf.rank = finrank ℝ (vectorSpan ℝ ({v} : Set E)) + 1 at this
    rw [vectorSpan_singleton, finrank_bot] at this
    exact this
  have htop : top.rank = d + 2 := by
    have := Face.rank_eq_finrank_vectorSpan_add_one top hPne
    change top.rank = finrank ℝ (vectorSpan ℝ X) + 1 at this
    omega
  obtain ⟨Y, hY, Ψ, hΨ⟩ := hX.exists_orderIso_Icc hvf
  have hrk := hΨ ⟨top, hvf, le_rfl⟩
  set Ytop : Face Y := Ψ ⟨top, hvf, le_rfl⟩
  have hYtop : Ytop.rank = d + 1 := by
    change Ytop.rank + vf.rank = top.rank at hrk
    omega
  have hYne : (Ytop : Set E).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← Face.rank_eq_zero_iff]
    omega
  have hYtopY : (Ytop : Set E) = Y := by
    refine subset_antisymm Ytop.isFaceOf.isExtreme.subset ?_
    let topY : Face Y := ⟨Y, IsFaceOf.self hY.convex⟩
    have : Ψ.symm topY ≤ ⟨top, hvf, le_rfl⟩ := (Ψ.symm topY).property.2
    have h2 : topY ≤ Ytop := by
      simpa using Ψ.monotone this
    exact h2
  have hvs := Face.rank_eq_finrank_vectorSpan_add_one Ytop hYne
  rw [hYtopY] at hvs
  refine ⟨Y, hY, by omega, fun k ↦ ?_⟩
  let e₁ : {K : Face X // K.rank = k + 1 ∧ v ∈ (K : Set E)} ≃
      {H : Set.Icc vf top // H.val.rank = k + 1} :=
    { toFun := fun K ↦ ⟨⟨K.val, singleton_subset_iff.2 K.property.2,
        K.val.isFaceOf.isExtreme.subset⟩, K.property.1⟩
      invFun := fun H ↦ ⟨H.val.val, H.property, H.val.property.1 rfl⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine Nat.card_congr (e₁.trans (Equiv.subtypeEquiv Ψ.toEquiv fun H ↦ ?_))
  have := hΨ H
  change (Ψ H).rank + vf.rank = H.val.rank at this
  change H.val.rank = k + 1 ↔ (Ψ H).rank = k
  omega

/-! ### (C1) The planar bound at a vertex -/

/-- **The planar bound at a vertex**: a vertex `v` of
a four-polytope `X` lies in at most `3 e_v - 6` faces of rank `3`, where `e_v` is the number of
faces of rank `2` through `v`. This is `f₁ ≤ 3 f₀ - 6` for the three-dimensional vertex figure
`Y` of `v`, whose faces of rank `2` and `1` are the `2`-faces and edges of `X` through `v`. -/
theorem natCard_twoFaces_mem_le (hX : PolytopeSet X)
    (h4 : Module.finrank ℝ (vectorSpan ℝ X) = 4) {v : E} (hv : v ∈ Set.extremePoints ℝ X) :
    (Nat.card {K : Face X // K.rank = 3 ∧ v ∈ (K : Set E)} : ℤ) ≤
      3 * Nat.card {K : Face X // K.rank = 2 ∧ v ∈ (K : Set E)} - 6 := by
  obtain ⟨Y, hY, hdY, hcard⟩ := hX.exists_vertexFigure_card hv (d := 3) h4
  rw [hcard 2, hcard 1, hY.natCard_rank_eq_one]
  have hYne : Y.Nonempty := by
    refine ne_empty_iff_nonempty.1 fun h0 ↦ ?_
    rw [h0, vectorSpan_empty, finrank_bot] at hdY
    omega
  have h3 := hY.edges_add_finsum_excess_twoFaces hdY
  have hnn : 0 ≤ ∑ᶠ C : {C : Face Y // C.rank = 3},
      (((Set.extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) := by
    refine finsum_nonneg fun C ↦ ?_
    have := three_le_ncard_extremePoints_twoFace hY C.val C.property
    omega
  omega

/-! ### (C2) Summing over the vertices -/

open scoped Classical in
/-- The vertices of a face `C` of a polytope `X`, counted as the vertices `v` of `X` with
`v ∈ C`. -/
private theorem ncard_extremePoints_eq_card_filter (hX : PolytopeSet X) (C : Face X) :
    (Set.extremePoints ℝ (C : Set E)).ncard =
      (hX.extremePoints_finite.toFinset.filter fun v ↦ v ∈ (C : Set E)).card := by
  have h : Set.extremePoints ℝ (C : Set E) = (C : Set E) ∩ Set.extremePoints ℝ X :=
    C.isFaceOf.extremePoints_eq
  rw [← Set.ncard_coe_finset, h]
  congr 1
  ext v
  simp [and_comm]

/-- **Double count of the pairs (vertex, face through it)**: the numbers of vertices of the faces
of rank `r` add up to the numbers of faces of rank `r` through each vertex, summed over the
vertices. -/
theorem finsum_ncard_extremePoints_rank_eq (hX : PolytopeSet X) (r : ℕ) :
    ∑ᶠ C : {C : Face X // C.rank = r}, (Set.extremePoints ℝ (C : Set E)).ncard =
      ∑ v ∈ hX.extremePoints_finite.toFinset,
        Nat.card {K : Face X // K.rank = r ∧ v ∈ (K : Set E)} := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite (Face X)
  set V := hX.extremePoints_finite.toFinset with hV
  let T : Finset (Face X) := Finset.univ.filter fun K ↦ K.rank = r
  have hdeg : ∀ v ∈ V, Nat.card {K : Face X // K.rank = r ∧ v ∈ (K : Set E)} =
      (T.filter fun K : Face X ↦ v ∈ (K : Set E)).card := fun v _ ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine congrArg Finset.card (Finset.ext fun K ↦ ?_)
    simp [T]
  calc ∑ᶠ C : {C : Face X // C.rank = r}, (Set.extremePoints ℝ (C : Set E)).ncard
      = ∑ C ∈ T, (Set.extremePoints ℝ (C : Set E)).ncard := by
        rw [finsum_eq_sum_of_fintype]
        exact (Finset.sum_subtype T (p := fun C : Face X ↦ C.rank = r)
          (fun C ↦ by simp [T]) fun C : Face X ↦ (Set.extremePoints ℝ (C : Set E)).ncard).symm
    _ = ∑ C ∈ T, (V.filter fun v ↦ v ∈ (C : Set E)).card :=
        Finset.sum_congr rfl fun C _ ↦ hX.ncard_extremePoints_eq_card_filter C
    _ = ∑ v ∈ V, (T.filter fun K : Face X ↦ v ∈ (K : Set E)).card :=
        (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (fun (v : E) (K : Face X) ↦ v ∈ (K : Set E))).symm
    _ = ∑ v ∈ V, Nat.card {K : Face X // K.rank = r ∧ v ∈ (K : Set E)} :=
        (Finset.sum_congr rfl hdeg).symm

/-- **The vertex-figure bound summed over the vertices**: in a four-polytope
the numbers of vertices of the `2`-faces add up to at most `6 f_1 - 6 f_0`. By
`natCard_twoFaces_mem_le` each vertex contributes at most `3 e_v - 6`, and `∑_v e_v = 2 f_1`
(`sum_natCard_edges_mem`, that is `natCard_flag_vertex_edge`). -/
theorem finsum_ncard_extremePoints_twoFaces_le (hX : PolytopeSet X)
    (h4 : Module.finrank ℝ (vectorSpan ℝ X) = 4) :
    (∑ᶠ C : {C : Face X // C.rank = 3}, ((Set.extremePoints ℝ (C : Set E)).ncard : ℤ)) ≤
      6 * (Nat.card {K : Face X // K.rank = 2} : ℤ) - 6 * (Set.extremePoints ℝ X).ncard := by
  classical
  have := hX.finite_face
  have hsum := hX.finsum_ncard_extremePoints_rank_eq 3
  have hdeg := hX.sum_natCard_edges_mem
  have hcast : (∑ᶠ C : {C : Face X // C.rank = 3}, ((Set.extremePoints ℝ (C : Set E)).ncard : ℤ)) =
      ∑ v ∈ hX.extremePoints_finite.toFinset,
        (Nat.card {K : Face X // K.rank = 3 ∧ v ∈ (K : Set E)} : ℤ) := by
    have := congrArg (Nat.cast : ℕ → ℤ) hsum
    rw [Nat.cast_sum] at this
    rw [← this, Nat.cast_finsum]
  rw [hcast]
  calc ∑ v ∈ hX.extremePoints_finite.toFinset,
        (Nat.card {K : Face X // K.rank = 3 ∧ v ∈ (K : Set E)} : ℤ)
      ≤ ∑ v ∈ hX.extremePoints_finite.toFinset,
        (3 * (Nat.card {K : Face X // K.rank = 2 ∧ v ∈ (K : Set E)} : ℤ) - 6) :=
        Finset.sum_le_sum fun v hv ↦
          hX.natCard_twoFaces_mem_le h4 (hX.extremePoints_finite.mem_toFinset.1 hv)
    _ = 6 * (Nat.card {K : Face X // K.rank = 2} : ℤ) - 6 * (Set.extremePoints ℝ X).ncard := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          ← Set.ncard_eq_toFinset_card _ hX.extremePoints_finite]
        have := congrArg (Nat.cast : ℕ → ℤ) hdeg
        rw [Nat.cast_sum] at this
        rw [this]
        push_cast
        ring

/-! ### (C3), (C4) The charge bound -/

/-- **`Δ₂` of a four-polytope**: `Δ₂(X) ≤ 3 (f_1 - f_0 - f_3)`, in `ℤ`. By Euler's relation
`f_2 = f_1 - f_0 + f_3` and `∑_C f_0(C) ≤ 6 f_1 - 6 f_0`. -/
theorem finsum_excess_twoFaces_le_of_finrank_eq_four (hX : PolytopeSet X)
    (h4 : Module.finrank ℝ (vectorSpan ℝ X) = 4) :
    ∑ᶠ C : {C : Face X // C.rank = 3}, (((Set.extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) ≤
      3 * ((Nat.card {K : Face X // K.rank = 2} : ℤ) - (Set.extremePoints ℝ X).ncard -
        Nat.card {K : Face X // K.rank = 4}) := by
  have hfin := hX.finite_face
  have h2 := hX.finsum_ncard_extremePoints_twoFaces_le h4
  have he := hX.euler_four h4
  rw [hX.natCard_rank_eq_one] at he
  have hsub : ∑ᶠ C : {C : Face X // C.rank = 3},
      (((Set.extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) =
      (∑ᶠ C : {C : Face X // C.rank = 3}, ((Set.extremePoints ℝ (C : Set E)).ncard : ℤ)) -
        3 * Nat.card {K : Face X // K.rank = 3} := by
    have := Fintype.ofFinite {C : Face X // C.rank = 3}
    rw [finsum_sub_distrib (Set.toFinite _) (Set.toFinite _)]
    congr 1
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_comm]
  rw [hsub]
  linarith

/-- **A charge bound for four-polytopes**: every polytope `X` of dimension
`4` satisfies `g₂^tor(X) ≤ 4 f_1 - 7 f_0 - 3 f_3 + 10`, where `f_k` is the number of faces of
rank `k + 1`. With `v = f_0 - 5`, `u = f_1 - 2 f_0` and `e = f_3 - 5`, this reads
`3 e + g ≤ v + 4 u`. -/
theorem toricG2_le_of_finrank_eq_four (hX : PolytopeSet X)
    (h4 : Module.finrank ℝ (vectorSpan ℝ X) = 4) :
    toricG2 X ≤ 4 * (Nat.card {K : Face X // K.rank = 2} : ℤ) - 7 * (Set.extremePoints ℝ X).ncard -
      3 * Nat.card {K : Face X // K.rank = 4} + 10 := by
  have h3 := hX.finsum_excess_twoFaces_le_of_finrank_eq_four h4
  unfold toricG2
  rw [h4]
  norm_num [Nat.choose]
  linarith

end PolytopeSet

end KalaiD5
