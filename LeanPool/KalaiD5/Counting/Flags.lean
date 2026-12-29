/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.FlagFibres
public import LeanPool.KalaiD5.Counting.LowDimEuler

/-!
# Flag counts of five-polytopes and the three flag identities

Flags are written inline, exactly as in `KalaiD5.Counting.FlagFibres`, and `f_S` is the `Nat.card`
of the subtype of flags; no new definition is made.

* `PolytopeSet.natCard_flag_vertex_mid_top_eq_finsum`: `(v, H, F) ↦ (v, F)` with its fibre;
* `PolytopeSet.natCard_flag_vertex_twoFace_eq_finsum`, `natCard_flag_twoFace_top_eq_finsum` and
  `natCard_flag_vertex_twoFace_top_eq_finsum`: the sums over the `2`-faces `C` of
  the flag-fibre count, by the maps `(v, C) ↦ C`, `(C, F) ↦ C` and `(v, C, F) ↦ C`;
* `PolytopeSet.natCard_flag_one_four_eq`, `natCard_flag_zero_three_eq` and
  `natCard_flag_zero_two_four_eq`: the three flag identities, in `ℤ`, for a
  five-polytope. Facets have rank `5`, ridges rank `4`, `2`-faces rank `3`, edges rank `2` and
  vertices rank `1`.

The first identity sums `euler_four` over the facets; the second sums the Euler relation on the
intervals `[{v}, X]` over the vertices; the third sums `euler_vertex_facet` over the vertex–facet
pairs.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-! ### Counting through the fibres of a map -/

/-- The cardinality of a finite type is the sum of the cardinalities of the fibres of any map
`f : α → β` to a finite type. -/
private theorem natCard_eq_finsum_fiber {α β : Type*} [Finite α] [Finite β] (f : α → β) :
    Nat.card α = ∑ᶠ b : β, Nat.card {a // f a = b} := by
  have := Fintype.ofFinite β
  rw [finsum_eq_sum_of_fintype, ← Nat.card_sigma]
  exact Nat.card_congr (Equiv.sigmaFiberEquiv f).symm

/-! ### The general counting maps -/

/-- The map `(v, H, F) ↦ (v, F)` sends the triples of ranks
`(1, j, n)` to the pairs of ranks `(1, n)`, and the fibre over `(v, F)` is the set of faces `H`
with `v ≤ H ≤ F` of rank `j`. No dimension hypothesis is needed. -/
theorem natCard_flag_vertex_mid_top_eq_finsum (hX : PolytopeSet X) (j n : ℕ) :
    Nat.card {t : Face X × Face X × Face X // t.1.rank = 1 ∧ t.2.1.rank = j ∧ t.2.2.rank = n ∧
        t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} =
      ∑ᶠ p : {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = n ∧ p.1 ≤ p.2},
        Nat.card {H : Face X // p.val.1 ≤ H ∧ H ≤ p.val.2 ∧ H.rank = j} := by
  have := hX.finite_face
  -- the counting map
  let f : {t : Face X × Face X × Face X // t.1.rank = 1 ∧ t.2.1.rank = j ∧ t.2.2.rank = n ∧
        t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} →
      {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = n ∧ p.1 ≤ p.2} :=
    fun t ↦ ⟨(t.val.1, t.val.2.2), t.property.1, t.property.2.2.1,
        t.property.2.2.2.1.trans t.property.2.2.2.2⟩
  rw [natCard_eq_finsum_fiber f]
  refine finsum_congr fun p ↦ ?_
  -- its fibre over `(v, F)`
  refine Nat.card_congr
    { toFun := fun t ↦ ⟨t.val.val.2.1,
        (congrArg (fun q ↦ q.val.1) t.property).symm.trans_le t.val.property.2.2.2.1,
        t.val.property.2.2.2.2.trans_eq (congrArg (fun q ↦ q.val.2) t.property), t.val.property.2.1⟩
      invFun := fun H ↦ ⟨⟨(p.val.1, H.val, p.val.2), p.property.1, H.property.2.2, p.property.2.1,
          H.property.1, H.property.2.1⟩, rfl⟩
      left_inv := fun ⟨⟨⟨v, H, F⟩, ht⟩, hp⟩ ↦ by subst hp; rfl
      right_inv := fun _ ↦ rfl }

/-- The vertices of a face `C` (the faces of rank `1` below `C`) are counted by the extreme points
of `C`. -/
private theorem natCard_vertices_le (hX : PolytopeSet X) (C : Face X) :
    Nat.card {v : Face X // v ≤ C ∧ v.rank = 1} = (Set.extremePoints ℝ (C : Set E)).ncard := by
  have h := (C.isFaceOf.polytopeSet hX).natCard_rank_eq_one
  exact (Face.natCard_rank_eq C 1).symm.trans h

/-- The map `(v, C) ↦ C` sends the vertex–`2`-face pairs to the
`2`-faces (faces of rank `3`), with fibre over `C` the vertices of `C`. Hence
`f_{02}(X) = ∑_C f_0(C)`. -/
theorem natCard_flag_vertex_twoFace_eq_finsum (hX : PolytopeSet X) :
    Nat.card {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = 3 ∧ p.1 ≤ p.2} =
      ∑ᶠ C : {C : Face X // C.rank = 3}, (Set.extremePoints ℝ (C : Set E)).ncard := by
  have := hX.finite_face
  -- the counting map
  let f : {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = 3 ∧ p.1 ≤ p.2} →
      {C : Face X // C.rank = 3} := fun p ↦ ⟨p.val.2, p.property.2.1⟩
  rw [natCard_eq_finsum_fiber f]
  refine finsum_congr fun C ↦ ?_
  -- its fibre over `C`: the vertices of `C`
  rw [← natCard_vertices_le hX C.val]
  refine Nat.card_congr
    { toFun := fun p ↦ ⟨p.val.val.1, p.val.property.2.2.trans_eq (congrArg Subtype.val p.property),
        p.val.property.1⟩
      invFun := fun v ↦ ⟨⟨(v.val, C.val), v.property.2, C.property, v.property.1⟩, rfl⟩
      left_inv := fun ⟨⟨⟨v, C'⟩, hp⟩, hC⟩ ↦ by subst hC; rfl
      right_inv := fun _ ↦ rfl }

/-- The map `(C, F) ↦ C` sends the pairs of ranks `(3, n)` to the
`2`-faces, with fibre over `C` the faces of rank `n` containing `C`. For `n = 5` this is
`f_{24}(X) = ∑_C φ(C)`. -/
theorem natCard_flag_twoFace_top_eq_finsum (hX : PolytopeSet X) (n : ℕ) :
    Nat.card {p : Face X × Face X // p.1.rank = 3 ∧ p.2.rank = n ∧ p.1 ≤ p.2} =
      ∑ᶠ C : {C : Face X // C.rank = 3}, Nat.card {F : Face X // C ≤ F ∧ F.rank = n} := by
  have := hX.finite_face
  -- the counting map
  let f : {p : Face X × Face X // p.1.rank = 3 ∧ p.2.rank = n ∧ p.1 ≤ p.2} →
      {C : Face X // C.rank = 3} := fun p ↦ ⟨p.val.1, p.property.1⟩
  rw [natCard_eq_finsum_fiber f]
  refine finsum_congr fun C ↦ ?_
  -- its fibre over `C`: the faces of rank `n` containing `C`
  refine Nat.card_congr
    { toFun := fun p ↦ ⟨p.val.val.2,
        (congrArg Subtype.val p.property).symm.trans_le p.val.property.2.2, p.val.property.2.1⟩
      invFun := fun F ↦ ⟨⟨(C.val, F.val), C.property, F.property.2, F.property.1⟩, rfl⟩
      left_inv := fun ⟨⟨⟨C', F⟩, hp⟩, hC⟩ ↦ by subst hC; rfl
      right_inv := fun _ ↦ rfl }

/-- The map `(v, C, F) ↦ C` sends the triples of ranks `(1, 3, n)`
to the `2`-faces. The fibre over `C` is the product of the vertices of `C` and the faces of rank
`n` containing `C` (a vertex of `C` lies in every face containing `C`). For `n = 5` this is
`f_{024}(X) = ∑_C f_0(C) φ(C)`. -/
theorem natCard_flag_vertex_twoFace_top_eq_finsum (hX : PolytopeSet X) (n : ℕ) :
    Nat.card {t : Face X × Face X × Face X // t.1.rank = 1 ∧ t.2.1.rank = 3 ∧ t.2.2.rank = n ∧
        t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} =
      ∑ᶠ C : {C : Face X // C.rank = 3},
        (Set.extremePoints ℝ (C : Set E)).ncard * Nat.card {F : Face X // C ≤ F ∧ F.rank = n} := by
  have := hX.finite_face
  -- the counting map
  let f : {t : Face X × Face X × Face X // t.1.rank = 1 ∧ t.2.1.rank = 3 ∧ t.2.2.rank = n ∧
        t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} → {C : Face X // C.rank = 3} :=
    fun t ↦ ⟨t.val.2.1, t.property.2.1⟩
  rw [natCard_eq_finsum_fiber f]
  refine finsum_congr fun C ↦ ?_
  -- its fibre over `C`: the vertices of `C` times the faces of rank `n` containing `C`
  rw [← natCard_vertices_le hX C.val, ← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun t ↦ (⟨t.val.val.1,
        t.val.property.2.2.2.1.trans_eq (congrArg Subtype.val t.property), t.val.property.1⟩,
        ⟨t.val.val.2.2, (congrArg Subtype.val t.property).symm.trans_le t.val.property.2.2.2.2,
            t.val.property.2.2.1⟩)
      invFun := fun q ↦ ⟨⟨(q.1.val, C.val, q.2.val), q.1.property.2, C.property, q.2.property.2,
          q.1.property.1, q.2.property.1⟩, rfl⟩
      left_inv := fun ⟨⟨⟨v, e, F⟩, ht⟩, hp⟩ ↦ by subst hp; rfl
      right_inv := fun _ ↦ rfl }

/-! ### Ranks and intervals -/

/-- A face `a ≤ b` of the same rank as `b` is `b`. -/
private theorem eq_of_le_of_rank_eq (hX : PolytopeSet X) {a b : Face X} (hab : a ≤ b)
    (hr : a.rank = b.rank) : a = b := by
  by_contra h
  have := Face.rank_strictMono hX (lt_of_le_of_ne hab h)
  omega

/-- If `d = 5`, the whole polytope, as a face of itself, has rank `6`. -/
private theorem rank_self_eq_six (hX : PolytopeSet X)
    (hd : Module.finrank ℝ (vectorSpan ℝ X) = 5) :
    (⟨X, IsFaceOf.self hX.convex⟩ : Face X).rank = 6 := by
  have hne : X.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    rw [vectorSpan_empty, finrank_bot] at hd
    omega
  rw [Face.rank_eq_finrank_vectorSpan_add_one _ hne]
  exact congrArg (· + 1) hd

/-! ### The first identity: summing `euler_four` over the facets -/

/-- A face `G` of rank `5` of a polytope is a nonempty polytope of dimension `4`. -/
private theorem finrank_vectorSpan_facet (G : Face X) (hG : G.rank = 5) :
    Module.finrank ℝ (vectorSpan ℝ (G : Set E)) = 4 := by
  have hne : (G : Set E).Nonempty :=
    ne_empty_iff_nonempty.1 fun h0 ↦ by simp [(Face.rank_eq_zero_iff G).2 h0] at hG
  have := Face.rank_eq_finrank_vectorSpan_add_one G hne
  omega

/-- `f_{i4}(X) = ∑_F f_i(F)` over the facets `F` (rank `5`), as an integer. -/
private theorem natCard_flag_facet_eq_sum (hX : PolytopeSet X) (i : ℕ) :
    (Nat.card {p : Face X × Face X // p.1.rank = i + 1 ∧ p.2.rank = 5 ∧ p.1 ≤ p.2} : ℤ) =
      ∑ᶠ G : {G : Face X // G.rank = 5}, (Nat.card {H : Face (G : Set E) // H.rank = i + 1} : ℤ) :=
  by
  have := hX.finite_face
  rw [natCard_flag_pair_eq_finsum hX i 4]
  rw [Nat.cast_finsum]

/-- **The first flag identity**: for a five-polytope,
`f_{14} = f_{04} + f_{24} - 2 f_3`, in `ℤ`. Here `f_{14}`, `f_{04}` and `f_{24}` count the pairs of
ranks `(2, 5)`, `(1, 5)` and `(3, 5)`, and `f_3` the ridges (rank `4`). It sums `euler_four` over
the
facets, using `natCard_flag_pair_eq_finsum`, and `natCard_flag_ridge_facet`. -/
theorem natCard_flag_one_four_eq (hX : PolytopeSet X)
    (hd : Module.finrank ℝ (vectorSpan ℝ X) = 5) :
    (Nat.card {p : Face X × Face X // p.1.rank = 2 ∧ p.2.rank = 5 ∧ p.1 ≤ p.2} : ℤ) =
      Nat.card {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = 5 ∧ p.1 ≤ p.2} +
        Nat.card {p : Face X × Face X // p.1.rank = 3 ∧ p.2.rank = 5 ∧ p.1 ≤ p.2} -
        2 * Nat.card {R : Face X // R.rank = 4} := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {G : Face X // G.rank = 5}
  have h0 := natCard_flag_facet_eq_sum hX 0
  have h1 := natCard_flag_facet_eq_sum hX 1
  have h2 := natCard_flag_facet_eq_sum hX 2
  have h3 := natCard_flag_facet_eq_sum hX 3
  have hridge := natCard_flag_ridge_facet hX (k := 3) hd
  have hsum : ∑ G : {G : Face X // G.rank = 5},
      ((Nat.card {K : Face (G : Set E) // K.rank = 1} : ℤ) -
        Nat.card {K : Face (G : Set E) // K.rank = 2} +
        Nat.card {K : Face (G : Set E) // K.rank = 3} -
        Nat.card {K : Face (G : Set E) // K.rank = 4}) = 0 :=
    Finset.sum_eq_zero fun G _ ↦
      euler_four (G.val.isFaceOf.polytopeSet hX) (finrank_vectorSpan_facet G.val G.property)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  rw [finsum_eq_sum_of_fintype] at h0 h1 h2 h3
  have hridge' : (Nat.card {p : Face X × Face X // p.1.rank = 4 ∧ p.2.rank = 5 ∧ p.1 ≤ p.2} : ℤ) =
      2 * Nat.card {R : Face X // R.rank = 4} := by exact_mod_cast hridge
  have h0' : (Nat.card {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = 5 ∧ p.1 ≤ p.2} : ℤ) =
      ∑ G : {G : Face X // G.rank = 5}, (Nat.card {K : Face (G : Set E) // K.rank = 1} : ℤ) := h0
  have h1' : (Nat.card {p : Face X × Face X // p.1.rank = 2 ∧ p.2.rank = 5 ∧ p.1 ≤ p.2} : ℤ) =
      ∑ G : {G : Face X // G.rank = 5}, (Nat.card {K : Face (G : Set E) // K.rank = 2} : ℤ) := h1
  have h2' : (Nat.card {p : Face X × Face X // p.1.rank = 3 ∧ p.2.rank = 5 ∧ p.1 ≤ p.2} : ℤ) =
      ∑ G : {G : Face X // G.rank = 5}, (Nat.card {K : Face (G : Set E) // K.rank = 3} : ℤ) := h2
  have h3' : (Nat.card {p : Face X × Face X // p.1.rank = 4 ∧ p.2.rank = 5 ∧ p.1 ≤ p.2} : ℤ) =
      ∑ G : {G : Face X // G.rank = 5}, (Nat.card {K : Face (G : Set E) // K.rank = 4} : ℤ) := h3
  linarith

/-! ### The second identity: summing the Euler relation over the intervals `[{v}, X]` -/

/-- Pairs `(v, H)` with `v` a vertex, grouped by `v`: the fibre is the set of faces of rank `k`
above `v`. -/
private theorem natCard_flag_vertex_eq_finsum (hX : PolytopeSet X) (k : ℕ) :
    Nat.card {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = k ∧ p.1 ≤ p.2} =
      ∑ᶠ v : {v : Face X // v.rank = 1}, Nat.card {H : Face X // v.val ≤ H ∧ H.rank = k} := by
  have := hX.finite_face
  let f : {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = k ∧ p.1 ≤ p.2} →
      {v : Face X // v.rank = 1} := fun p ↦ ⟨p.val.1, p.property.1⟩
  rw [natCard_eq_finsum_fiber f]
  refine finsum_congr fun v ↦ ?_
  refine Nat.card_congr
    { toFun := fun p ↦ ⟨p.val.val.2,
        (congrArg Subtype.val p.property).symm.trans_le p.val.property.2.2, p.val.property.2.1⟩
      invFun := fun H ↦ ⟨⟨(v.val, H.val), v.property, H.property.2, H.property.1⟩, rfl⟩
      left_inv := fun ⟨⟨⟨v', H⟩, hp⟩, hv⟩ ↦ by subst hv; rfl
      right_inv := fun _ ↦ rfl }

/-- **Euler's relation on `[{v}, X]`** for a vertex `v` of a five-polytope: if `a_k` is the number
of faces of rank `k` above `v`, then `a_2 - a_3 + a_4 - a_5 = 0`. The faces of rank `1` and `6`
above `v` are `v` and `X` only, and there is none of rank `0`. -/
private theorem euler_vertex_top (hX : PolytopeSet X)
    (hd : Module.finrank ℝ (vectorSpan ℝ X) = 5) (v : Face X) (hv : v.rank = 1) :
    (Nat.card {H : Face X // v ≤ H ∧ H.rank = 2} : ℤ) -
      Nat.card {H : Face X // v ≤ H ∧ H.rank = 3} +
      Nat.card {H : Face X // v ≤ H ∧ H.rank = 4} -
      Nat.card {H : Face X // v ≤ H ∧ H.rank = 5} = 0 := by
  have := hX.finite_face
  let T : Face X := ⟨X, IsFaceOf.self hX.convex⟩
  have hT : T.rank = 6 := rank_self_eq_six hX hd
  have hvT : v < T := by
    refine lt_of_le_of_ne (fun _ h ↦ v.isFaceOf.isExtreme.subset h) fun h ↦ ?_
    rw [h, hT] at hv
    omega
  have hcard : ∀ k, Nat.card {H : Face X // H ∈ Set.Icc v T ∧ H.rank = k} =
      Nat.card {H : Face X // v ≤ H ∧ H.rank = k} := fun k ↦
    Nat.card_congr (Equiv.subtypeEquivRight fun H ↦ by
      rw [Set.mem_Icc]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, fun _ h' ↦ H.isFaceOf.isExtreme.subset h'⟩,
        h.2⟩⟩)
  have h := finsum_mem_neg_one_pow_eq_sum_range (Set.Icc v T) Face.rank (N := 7)
    fun H hH ↦ by have := (Face.rank_strictMono hX).monotone hH.2; omega
  rw [hX.finsum_Icc_neg_one_pow_rank hvT] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hcard] at h
  have h0 : Nat.card {H : Face X // v ≤ H ∧ H.rank = 0} = 0 := by
    refine Nat.card_eq_zero.2 (Or.inl ⟨fun H ↦ ?_⟩)
    have := (Face.rank_strictMono hX).monotone H.property.1
    omega
  have h1 : Nat.card {H : Face X // v ≤ H ∧ H.rank = 1} = 1 := by
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun H L ↦ ?_⟩, ⟨⟨v, le_rfl, hv⟩⟩⟩
    exact Subtype.ext ((eq_of_le_of_rank_eq hX H.property.1 (by rw [H.property.2, hv])).symm.trans
      (eq_of_le_of_rank_eq hX L.property.1 (by rw [L.property.2, hv])))
  have h6 : Nat.card {H : Face X // v ≤ H ∧ H.rank = 6} = 1 := by
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun H L ↦ ?_⟩, ⟨⟨T, hvT.le, hT⟩⟩⟩
    have key : ∀ H : {H : Face X // v ≤ H ∧ H.rank = 6}, H.val = T := fun H ↦
      eq_of_le_of_rank_eq hX (fun _ h' ↦ H.val.isFaceOf.isExtreme.subset h') (by rw [H.property.2,
                                                                                   hT])
    exact Subtype.ext ((key H).trans (key L).symm)
  rw [h0, h1, h6] at h
  push_cast at h
  linarith

/-- **The second flag identity**: for a five-polytope,
`f_{03} = f_{04} + f_{02} - 2 f_1`, in `ℤ`. Here `f_{03}`, `f_{04}` and `f_{02}` count the pairs of
ranks `(1, 4)`, `(1, 5)` and `(1, 3)`, and `f_1` the edges (rank `2`). This is the polarity-free
route: it sums `euler_vertex_top`, the Euler relation on `[{v}, X]`, over the vertices, and uses
`natCard_flag_vertex_edge`. -/
theorem natCard_flag_zero_three_eq (hX : PolytopeSet X)
    (hd : Module.finrank ℝ (vectorSpan ℝ X) = 5) :
    (Nat.card {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = 4 ∧ p.1 ≤ p.2} : ℤ) =
      Nat.card {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = 5 ∧ p.1 ≤ p.2} +
        Nat.card {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = 3 ∧ p.1 ≤ p.2} -
        2 * Nat.card {e : Face X // e.rank = 2} := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {v : Face X // v.rank = 1}
  have hsum : ∑ v : {v : Face X // v.rank = 1},
      ((Nat.card {H : Face X // v.val ≤ H ∧ H.rank = 2} : ℤ) -
        Nat.card {H : Face X // v.val ≤ H ∧ H.rank = 3} +
        Nat.card {H : Face X // v.val ≤ H ∧ H.rank = 4} -
        Nat.card {H : Face X // v.val ≤ H ∧ H.rank = 5}) = 0 :=
    Finset.sum_eq_zero fun v _ ↦ euler_vertex_top hX hd v.val v.property
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  have key : ∀ k, (Nat.card {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = k ∧ p.1 ≤ p.2} :
      ℤ) = ∑ v : {v : Face X // v.rank = 1}, (Nat.card {H : Face X // v.val ≤ H ∧ H.rank =
          k} : ℤ) :=
    fun k ↦ by
      rw [natCard_flag_vertex_eq_finsum hX k, Nat.cast_finsum, finsum_eq_sum_of_fintype]
  have e1 := natCard_flag_vertex_edge hX
  have e1' : (Nat.card {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = 2 ∧ p.1 ≤ p.2} : ℤ) =
      2 * Nat.card {e : Face X // e.rank = 2} := by exact_mod_cast e1
  have k2 := key 2
  have k3 := key 3
  have k4 := key 4
  have k5 := key 5
  linarith

/-! ### The third identity: summing `euler_vertex_facet` over the vertex–facet pairs -/

/-- **Euler's relation between a vertex and a facet**, for faces `v ≤ F` of ranks `1` and `5`:
`euler_vertex_facet` with the faces between `v` and `F` written through the order. -/
private theorem euler_between (hX : PolytopeSet X) {v F : Face X} (hv : v.rank = 1)
    (hF : F.rank = 5) (hvF : v ≤ F) :
    (Nat.card {H : Face X // v ≤ H ∧ H ≤ F ∧ H.rank = 2} : ℤ) -
      Nat.card {H : Face X // v ≤ H ∧ H ≤ F ∧ H.rank = 3} +
      Nat.card {H : Face X // v ≤ H ∧ H ≤ F ∧ H.rank = 4} = 2 := by
  obtain ⟨w, hw, hvw⟩ := (Face.rank_eq_one_iff hX v).1 hv
  have hwF : w ∈ (F : Set E) := hvF (show w ∈ (v : Set E) by rw [hvw]; exact mem_singleton w)
  have h := euler_vertex_facet hX hF hw hwF
  have hcard : ∀ j, Nat.card {H : Face X // v ≤ H ∧ H ≤ F ∧ H.rank = j} =
      Nat.card {H : Face X // w ∈ (H : Set E) ∧ (H : Set E) ⊆ F ∧ H.rank = j} := fun j ↦
    Nat.card_congr (Equiv.subtypeEquivRight fun H ↦ by
      change (v : Set E) ⊆ H ∧ _ ↔ _
      rw [hvw, singleton_subset_iff]
      rfl)
  rw [hcard 2, hcard 3, hcard 4]
  exact h

/-- **The third flag identity**: for a five-polytope,
`f_{024} = 2 f_{14} + 2 f_{03} - 2 f_{04}`, in `ℤ`. Here `f_{024}` counts the triples of ranks
`(1, 3, 5)`, and `f_{14}`, `f_{03}`, `f_{04}` the pairs of ranks `(2, 5)`, `(1, 4)`, `(1, 5)`. It
sums `euler_vertex_facet` over the vertex–facet pairs, using
`natCard_flag_vertex_mid_top_eq_finsum`, `natCard_flag_vertex_edge_face` and
`natCard_flag_vertex_ridge_facet`. -/
theorem natCard_flag_zero_two_four_eq (hX : PolytopeSet X)
    (hd : Module.finrank ℝ (vectorSpan ℝ X) = 5) :
    (Nat.card {t : Face X × Face X × Face X // t.1.rank = 1 ∧ t.2.1.rank = 3 ∧ t.2.2.rank = 5 ∧
        t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} : ℤ) =
      2 * Nat.card {p : Face X × Face X // p.1.rank = 2 ∧ p.2.rank = 5 ∧ p.1 ≤ p.2} +
        2 * Nat.card {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = 4 ∧ p.1 ≤ p.2} -
        2 * Nat.card {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = 5 ∧ p.1 ≤ p.2} := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = 5 ∧ p.1 ≤ p.2}
  have key : ∀ j, (Nat.card {t : Face X × Face X × Face X // t.1.rank = 1 ∧ t.2.1.rank = j ∧
        t.2.2.rank = 5 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} : ℤ) =
      ∑ p : {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = 5 ∧ p.1 ≤ p.2},
        (Nat.card {H : Face X // p.val.1 ≤ H ∧ H ≤ p.val.2 ∧ H.rank = j} : ℤ) := fun j ↦ by
    rw [natCard_flag_vertex_mid_top_eq_finsum hX j 5, Nat.cast_finsum, finsum_eq_sum_of_fintype]
  have hsum : ∑ p : {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = 5 ∧ p.1 ≤ p.2},
      ((Nat.card {H : Face X // p.val.1 ≤ H ∧ H ≤ p.val.2 ∧ H.rank = 2} : ℤ) -
        Nat.card {H : Face X // p.val.1 ≤ H ∧ H ≤ p.val.2 ∧ H.rank = 3} +
        Nat.card {H : Face X // p.val.1 ≤ H ∧ H ≤ p.val.2 ∧ H.rank = 4}) =
      ∑ p : {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = 5 ∧ p.1 ≤ p.2}, (2 : ℤ) :=
    Finset.sum_congr rfl fun p _ ↦ euler_between hX p.property.1 p.property.2.1 p.property.2.2
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card] at hsum
  have k2 := key 2
  have k3 := key 3
  have k4 := key 4
  have e2 := natCard_flag_vertex_edge_face hX 5
  have e4 := natCard_flag_vertex_ridge_facet hX (k := 3) hd
  have e2' : (Nat.card {t : Face X × Face X × Face X // t.1.rank = 1 ∧ t.2.1.rank = 2 ∧
        t.2.2.rank = 5 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} : ℤ) =
      2 * Nat.card {p : Face X × Face X // p.1.rank = 2 ∧ p.2.rank = 5 ∧ p.1 ≤ p.2} := by
    exact_mod_cast e2
  have e4' : (Nat.card {t : Face X × Face X × Face X // t.1.rank = 1 ∧ t.2.1.rank = 4 ∧
        t.2.2.rank = 5 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} : ℤ) =
      2 * Nat.card {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = 4 ∧ p.1 ≤ p.2} := by
    exact_mod_cast e4
  simp only [nsmul_eq_mul] at hsum
  linarith

end PolytopeSet

end KalaiD5
