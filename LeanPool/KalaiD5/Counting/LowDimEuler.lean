/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import LeanPool.KalaiD5.Counting.Euler
public import LeanPool.KalaiD5.Geometry.PolygonEdges

/-!
# Euler's relation in dimensions two to five, and the three-polytope count

Write `f_i(X) = Nat.card {K : Face X // K.rank = i + 1}`; all alternating sums are in `ℤ`.
* `PolytopeSet.natCard_rank_eq_one`: `f_0(X)` is the number of vertices.
* `PolytopeSet.sum_range_neg_one_pow_natCard_rank`: the graded form of Euler's relation, grouping
  the faces by rank, which lies in `[0, d + 1]`.
* `PolytopeSet.euler_three`, `euler_four`, `euler_five`: Euler's relation in dimensions three to
  five. The empty face and `X` itself are the only faces of rank `0` and `d + 1`. Clause (a) is
  `PolytopeSet.natCard_polygon_edges` with `natCard_rank_eq_one`, and "every edge lies in exactly
  two `2`-faces" is `Face.ncard_covers_eq_two_of_rank_add_two`.
* `PolytopeSet.euler_vertex_facet`: clause (e), from `finsum_Icc_neg_one_pow_rank` for `[{v}, F]`.
* `PolytopeSet.finsum_ncard_extremePoints_twoFaces` and
  `PolytopeSet.edges_add_finsum_excess_twoFaces`: the double count of edges in `2`-faces of a
  `3`-polytope.

Everything is general: no topology, and dimension enters only through the stated hypotheses.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Grouping by rank -/

/-- Grouping a signed count over a subset `s` of a finite type by the value of `g`, which is below
`N` on `s`. -/
theorem finsum_mem_neg_one_pow_eq_sum_range {α : Type*} [Finite α] (s : Set α) (g : α → ℕ)
    {N : ℕ} (hN : ∀ a ∈ s, g a < N) :
    ∑ᶠ a ∈ s, (-1 : ℤ) ^ g a =
      ∑ k ∈ Finset.range N, (-1 : ℤ) ^ k * Nat.card {a // a ∈ s ∧ g a = k} := by
  classical
  have := Fintype.ofFinite α
  rw [finsum_mem_eq_finite_toFinset_sum _ s.toFinite]
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.range N)
    (fun a ha ↦ Finset.mem_range.2 (hN a (s.toFinite.mem_toFinset.1 ha)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl (fun a ha ↦ by rw [(Finset.mem_filter.1 ha).2]), Finset.sum_const,
    nsmul_eq_mul, mul_comm, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 3
  ext a
  simp

/-! ### Vertices, the empty face and the top face -/

namespace PolytopeSet

/-- `f_0(X)` is the number of vertices: the faces of rank `1` are the singletons of the vertices
(with `Face.rank_eq_one_iff`). -/
theorem natCard_rank_eq_one (hP : PolytopeSet X) :
    Nat.card {K : Face X // K.rank = 1} = (Set.extremePoints ℝ X).ncard := by
  let g : Set.extremePoints ℝ X → Face X := fun v ↦
    ⟨{v.val}, convex_singleton _, isExtreme_singleton.2 v.property⟩
  have hg : Function.Injective g := fun v w h ↦
    Subtype.ext (singleton_eq_singleton_iff.1 (congrArg (fun K : Face X ↦ (K : Set E)) h))
  have hrange : Set.range g = {K : Face X | K.rank = 1} := by
    ext K
    change (∃ v, g v = K) ↔ K.rank = 1
    rw [Face.rank_eq_one_iff hP]
    refine ⟨fun ⟨v, hv⟩ ↦ ⟨v.val, v.property, by rw [← hv]; rfl⟩, fun ⟨v, hv, h⟩ ↦ ⟨⟨v, hv⟩, ?_⟩⟩
    exact SetLike.coe_injective h.symm
  have h1 : Nat.card {K : Face X // K.rank = 1} = Nat.card (Set.range g) := by
    rw [hrange]; rfl
  rw [h1, ← Nat.card_congr (Equiv.ofInjective g hg), Nat.card_coe_set_eq]

/-- The empty face is the only face of rank `0`. -/
theorem natCard_rank_eq_zero (X : Set E) : Nat.card {K : Face X // K.rank = 0} = 1 := by
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun K L ↦ Subtype.ext (SetLike.coe_injective ?_)⟩,
    ⟨⟨⟨∅, IsFaceOf.empty⟩, (Face.rank_eq_zero_iff _).2 rfl⟩⟩⟩
  rw [(Face.rank_eq_zero_iff K.val).1 K.property, (Face.rank_eq_zero_iff L.val).1 L.property]

/-- A nonempty polytope `X` is the only face of rank `dim X + 1`. -/
theorem natCard_rank_eq_finrank_add_one (hX : PolytopeSet X) (hne : X.Nonempty) {d : ℕ}
    (hd : Module.finrank ℝ (vectorSpan ℝ X) = d) :
    Nat.card {K : Face X // K.rank = d + 1} = 1 := by
  subst hd
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun K L ↦ Subtype.ext (SetLike.coe_injective ?_)⟩,
    ⟨⟨⟨X, IsFaceOf.self hX.convex⟩, ?_⟩⟩⟩
  · rw [(Face.coe_eq_iff_rank_eq hX hne K.val).2 K.property,
        (Face.coe_eq_iff_rank_eq hX hne L.val).2 L.property]
  · exact (Face.coe_eq_iff_rank_eq hX hne ⟨X, IsFaceOf.self hX.convex⟩).1 rfl

/-- **The graded form of Euler's relation**: grouping the faces of a
`d`-polytope by rank, which lies in `[0, d + 1]`,
`∑_{k=0}^{d+1} (-1) ^ k * #{faces of rank k} = 0`. -/
theorem sum_range_neg_one_pow_natCard_rank (hX : PolytopeSet X) (hne : X.Nonempty) {d : ℕ}
    (hd : Module.finrank ℝ (vectorSpan ℝ X) = d) :
    ∑ k ∈ Finset.range (d + 2), (-1 : ℤ) ^ k * Nat.card {K : Face X // K.rank = k} = 0 := by
  have := hX.finite_face
  have h := finsum_mem_neg_one_pow_eq_sum_range (Set.univ : Set (Face X)) Face.rank (N := d + 2)
    fun K _ ↦ by have := Face.rank_le hX K; omega
  rw [finsum_mem_univ, hX.finsum_neg_one_pow_rank hne] at h
  simpa using h.symm

/-- A set of positive finrank is nonempty. -/
private theorem nonempty_of_finrank_eq {d : ℕ} (hd : d ≠ 0)
    (h : Module.finrank ℝ (vectorSpan ℝ X) = d) : X.Nonempty :=
  ne_empty_iff_nonempty.1 fun h0 ↦ hd (by rw [h0, vectorSpan_empty, finrank_bot] at h; exact h.symm)

/-- **Euler's relation for three-polytopes**:
`f_0 - f_1 + f_2 = 2`, where `f_i` is the number of faces of rank `i + 1`. -/
theorem euler_three (hX : PolytopeSet X) (h : Module.finrank ℝ (vectorSpan ℝ X) = 3) :
    (Nat.card {K : Face X // K.rank = 1} : ℤ) - Nat.card {K : Face X // K.rank = 2} +
      Nat.card {K : Face X // K.rank = 3} = 2 := by
  have hne := nonempty_of_finrank_eq (by norm_num) h
  have h0 := natCard_rank_eq_zero X
  have h4 : Nat.card {K : Face X // K.rank = 4} = 1 := natCard_rank_eq_finrank_add_one hX hne h
  have := hX.sum_range_neg_one_pow_natCard_rank hne h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h4] at this
  push_cast at this
  linarith

/-- **Euler's relation for four-polytopes**:
`f_0 - f_1 + f_2 - f_3 = 0`. -/
theorem euler_four (hX : PolytopeSet X) (h : Module.finrank ℝ (vectorSpan ℝ X) = 4) :
    (Nat.card {K : Face X // K.rank = 1} : ℤ) - Nat.card {K : Face X // K.rank = 2} +
      Nat.card {K : Face X // K.rank = 3} - Nat.card {K : Face X // K.rank = 4} = 0 := by
  have hne := nonempty_of_finrank_eq (by norm_num) h
  have h0 := natCard_rank_eq_zero X
  have h5 : Nat.card {K : Face X // K.rank = 5} = 1 := natCard_rank_eq_finrank_add_one hX hne h
  have := hX.sum_range_neg_one_pow_natCard_rank hne h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h5] at this
  push_cast at this
  linarith

/-- **Euler's relation for five-polytopes**:
`f_0 - f_1 + f_2 - f_3 + f_4 = 2`. -/
theorem euler_five (hX : PolytopeSet X) (h : Module.finrank ℝ (vectorSpan ℝ X) = 5) :
    (Nat.card {K : Face X // K.rank = 1} : ℤ) - Nat.card {K : Face X // K.rank = 2} +
      Nat.card {K : Face X // K.rank = 3} - Nat.card {K : Face X // K.rank = 4} +
      Nat.card {K : Face X // K.rank = 5} = 2 := by
  have hne := nonempty_of_finrank_eq (by norm_num) h
  have h0 := natCard_rank_eq_zero X
  have h6 : Nat.card {K : Face X // K.rank = 6} = 1 := natCard_rank_eq_finrank_add_one hX hne h
  have := hX.sum_range_neg_one_pow_natCard_rank hne h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h6] at this
  push_cast at this
  linarith

/-! ### Vertex-facet intervals -/

/-- The faces of `X` containing a vertex `v` inside a face `F` of rank `5` and of rank `j`:
the rank-`1` one is `{v}` and the rank-`5` one is `F`. -/
private theorem natCard_vertex_interval_rank_eq_one (hX : PolytopeSet X) {F : Face X} {v : E}
    (hv : v ∈ Set.extremePoints ℝ X) (hvF : v ∈ (F : Set E)) :
    Nat.card {H : Face X // v ∈ (H : Set E) ∧ (H : Set E) ⊆ F ∧ H.rank = 1} = 1 := by
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun H L ↦ ?_⟩,
    ⟨⟨⟨{v}, convex_singleton _, isExtreme_singleton.2 hv⟩, rfl, ?_, ?_⟩⟩⟩
  · have key : ∀ H : {H : Face X // v ∈ (H : Set E) ∧ (H : Set E) ⊆ F ∧ H.rank = 1},
        ((H.val : Face X) : Set E) = {v} := fun H ↦ by
      obtain ⟨w, -, hw⟩ := (Face.rank_eq_one_iff hX H.val).1 H.property.2.2
      have := H.property.1
      rw [hw, mem_singleton_iff] at this
      rw [hw, this]
    exact Subtype.ext (SetLike.coe_injective ((key H).trans (key L).symm))
  · exact singleton_subset_iff.2 hvF
  · exact (Face.rank_eq_one_iff hX _).2 ⟨v, hv, rfl⟩

private theorem natCard_vertex_interval_rank_eq_five (hX : PolytopeSet X) {F : Face X} {v : E}
    (hF : F.rank = 5) (hvF : v ∈ (F : Set E)) :
    Nat.card {H : Face X // v ∈ (H : Set E) ∧ (H : Set E) ⊆ F ∧ H.rank = 5} = 1 := by
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun H L ↦ ?_⟩, ⟨⟨F, hvF, subset_rfl, hF⟩⟩⟩
  have key : ∀ H : {H : Face X // v ∈ (H : Set E) ∧ (H : Set E) ⊆ F ∧ H.rank = 5},
      H.val = F := fun H ↦ by
    by_contra hne
    have := Face.rank_strictMono hX (lt_of_le_of_ne H.property.2.1 hne)
    omega
  exact Subtype.ext ((key H).trans (key L).symm)

private theorem natCard_vertex_interval_rank_eq_zero {F : Face X} {v : E} :
    Nat.card {H : Face X // v ∈ (H : Set E) ∧ (H : Set E) ⊆ F ∧ H.rank = 0} = 0 := by
  refine Nat.card_eq_zero.2 (Or.inl ⟨fun H ↦ ?_⟩)
  have := (Face.rank_eq_zero_iff H.val).1 H.property.2.2
  exact (this ▸ H.property.1 : v ∈ (∅ : Set E))

/-- **Euler's relation on a vertex-facet interval**: if `v`
is a vertex lying in a face `F` of rank `5` of `X`, and `a_j` is the number of faces `H` of `X`
with `v ∈ H ⊆ F` and `rk H = j + 1`, then `a_1 - a_2 + a_3 = 2`. This is
`finsum_Icc_neg_one_pow_rank` for `[{v}, F]`, whose only faces of rank `1` and `5` are `{v}` and
`F`. -/
theorem euler_vertex_facet (hX : PolytopeSet X) {F : Face X} (hF : F.rank = 5) {v : E}
    (hv : v ∈ Set.extremePoints ℝ X) (hvF : v ∈ (F : Set E)) :
    (Nat.card {H : Face X // v ∈ (H : Set E) ∧ (H : Set E) ⊆ F ∧ H.rank = 2} : ℤ) -
      Nat.card {H : Face X // v ∈ (H : Set E) ∧ (H : Set E) ⊆ F ∧ H.rank = 3} +
      Nat.card {H : Face X // v ∈ (H : Set E) ∧ (H : Set E) ⊆ F ∧ H.rank = 4} = 2 := by
  have := hX.finite_face
  let V : Face X := ⟨{v}, convex_singleton _, isExtreme_singleton.2 hv⟩
  have hVF : V < F := by
    refine lt_of_le_of_ne (show (V : Set E) ⊆ F from singleton_subset_iff.2 hvF) fun h ↦ ?_
    have := (Face.rank_eq_one_iff hX V).2 ⟨v, hv, rfl⟩
    rw [h, hF] at this
    omega
  have hmem : ∀ H : Face X, H ∈ Set.Icc V F ↔ v ∈ (H : Set E) ∧ (H : Set E) ⊆ F := fun H ↦ by
    rw [Set.mem_Icc]
    exact and_congr (singleton_subset_iff (a := v) (s := (H : Set E))) Iff.rfl
  have hcard : ∀ k, Nat.card {H : Face X // H ∈ Set.Icc V F ∧ H.rank = k} =
      Nat.card {H : Face X // v ∈ (H : Set E) ∧ (H : Set E) ⊆ F ∧ H.rank = k} := fun k ↦
    Nat.card_congr (Equiv.subtypeEquivRight fun H ↦ by rw [hmem, and_assoc])
  have h := finsum_mem_neg_one_pow_eq_sum_range (Set.Icc V F) Face.rank (N := 6)
    fun H hH ↦ by have := (Face.rank_strictMono hX).monotone hH.2; omega
  rw [hX.finsum_Icc_neg_one_pow_rank hVF] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hcard] at h
  rw [natCard_vertex_interval_rank_eq_zero, natCard_vertex_interval_rank_eq_one hX hv hvF,
    natCard_vertex_interval_rank_eq_five hX hF hvF] at h
  push_cast at h
  linarith

/-! ### Counting edges in the `2`-faces of a three-polytope -/

/-- A `2`-face `C` (rank `3`) of a polytope is a polygon, so its number of vertices is the number
of faces of `X` of rank `2` inside `C` (`natCard_polygon_edges` and `Face.natCard_rank_eq`). -/
theorem ncard_extremePoints_eq_natCard_edges (hX : PolytopeSet X) {C : Face X}
    (hC : C.rank = 3) :
    (Set.extremePoints ℝ (C : Set E)).ncard =
      Nat.card {K : Face X // (K : Set E) ⊆ C ∧ K.rank = 2} := by
  have hCne : (C : Set E).Nonempty :=
    ne_empty_iff_nonempty.1 fun h0 ↦ by simp [(Face.rank_eq_zero_iff C).2 h0] at hC
  have hpoly : PolytopeSet (C : Set E) := C.isFaceOf.polytopeSet hX
  have h2 : Module.finrank ℝ (vectorSpan ℝ (C : Set E)) = 2 := by
    have := Face.rank_eq_finrank_vectorSpan_add_one C hCne
    omega
  rw [← hpoly.natCard_polygon_edges h2]
  exact Face.natCard_rank_eq C 2

/-- **Double count of edges in `2`-faces**: in a `3`-polytope, the numbers of vertices of the
`2`-faces add up to twice the number of edges. A polygon has as many edges as vertices, and every
edge lies in exactly two `2`-faces (`Face.ncard_covers_eq_two_of_rank_add_two`). -/
theorem finsum_ncard_extremePoints_twoFaces (hX : PolytopeSet X)
    (h : Module.finrank ℝ (vectorSpan ℝ X) = 3) :
    ∑ᶠ C : {C : Face X // C.rank = 3}, (Set.extremePoints ℝ (C : Set E)).ncard =
      2 * Nat.card {K : Face X // K.rank = 2} := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite (Face X)
  have hne := nonempty_of_finrank_eq (by norm_num) h
  have hrk : (⟨X, IsFaceOf.self hX.convex⟩ : Face X).rank = 4 := by
    have := Face.rank_eq_finrank_vectorSpan_add_one (⟨X, IsFaceOf.self hX.convex⟩ : Face X) hne
    have h' : Module.finrank ℝ (vectorSpan ℝ ((⟨X, IsFaceOf.self hX.convex⟩ : Face X) : Set E)) =
        3 := h
    omega
  let T2 : Finset (Face X) := Finset.univ.filter fun K ↦ K.rank = 2
  let T3 : Finset (Face X) := Finset.univ.filter fun K ↦ K.rank = 3
  have hT2 : Nat.card {K : Face X // K.rank = 2} = T2.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hedge : ∀ C : Face X, C.rank = 3 → (Set.extremePoints ℝ (C : Set E)).ncard =
      (T2.filter fun K ↦ K ≤ C).card := fun C hC ↦ by
    rw [ncard_extremePoints_eq_natCard_edges hX hC, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    refine congrArg Finset.card (Finset.ext fun K ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, T2]
    exact and_comm
  have hcover : ∀ K ∈ T2, (T3.filter fun C ↦ K ≤ C).card = 2 := fun K hK ↦ by
    have hK2 : K.rank = 2 := (Finset.mem_filter.1 hK).2
    have := Face.ncard_covers_eq_two_of_rank_add_two hX K (by rw [hrk, hK2])
    rw [← this, ← Set.ncard_coe_finset]
    congr 1
    ext H
    rw [Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq]
    simp only [T3, Finset.mem_filter, Finset.mem_univ, true_and, hK2]
    refine ⟨fun ⟨hH, hKH⟩ ↦ ⟨lt_of_le_of_ne hKH fun e ↦ by rw [← e] at hH; omega, hH⟩,
      fun ⟨hKH, hH⟩ ↦ ⟨hH, hKH.le⟩⟩
  calc ∑ᶠ C : {C : Face X // C.rank = 3}, (Set.extremePoints ℝ (C : Set E)).ncard
      = ∑ C ∈ T3, (Set.extremePoints ℝ (C : Set E)).ncard := by
        rw [finsum_eq_sum_of_fintype]
        exact (Finset.sum_subtype T3 (p := fun C : Face X ↦ C.rank = 3)
          (fun C ↦ by simp [T3]) fun C : Face X ↦ (Set.extremePoints ℝ (C : Set E)).ncard).symm
    _ = ∑ C ∈ T3, (T2.filter fun K ↦ K ≤ C).card :=
        Finset.sum_congr rfl fun C hC ↦ hedge C (Finset.mem_filter.1 hC).2
    _ = ∑ K ∈ T2, (T3.filter fun C ↦ K ≤ C).card :=
        (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun K C : Face X ↦ K ≤ C)).symm
    _ = 2 * Nat.card {K : Face X // K.rank = 2} := by
        rw [Finset.sum_congr rfl hcover, Finset.sum_const, hT2, smul_eq_mul, mul_comm]

/-- **The three-polytope count**: for a `3`-polytope `X`, with the `2`-faces `C` as the faces of
rank `3`,
`f_1 + ∑_C (f_0(C) - 3) = 3 f_0 - 6`, in `ℤ`. It combines Euler's relation `euler_three`, the
double count `finsum_ncard_extremePoints_twoFaces` and `natCard_rank_eq_one`. -/
theorem edges_add_finsum_excess_twoFaces (hX : PolytopeSet X)
    (h : Module.finrank ℝ (vectorSpan ℝ X) = 3) :
    (Nat.card {K : Face X // K.rank = 2} : ℤ) +
      ∑ᶠ C : {C : Face X // C.rank = 3}, (((Set.extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) =
        3 * (Set.extremePoints ℝ X).ncard - 6 := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {C : Face X // C.rank = 3}
  have hE := hX.euler_three h
  have hsum := hX.finsum_ncard_extremePoints_twoFaces h
  rw [finsum_eq_sum_of_fintype] at hsum ⊢
  have hsum' : ∑ C : {C : Face X // C.rank = 3}, ((Set.extremePoints ℝ (C : Set E)).ncard : ℤ) =
      2 * Nat.card {K : Face X // K.rank = 2} := by exact_mod_cast hsum
  rw [Finset.sum_sub_distrib, hsum', Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← hX.natCard_rank_eq_one]
  simp only [nsmul_eq_mul]
  linarith

end PolytopeSet

end KalaiD5
