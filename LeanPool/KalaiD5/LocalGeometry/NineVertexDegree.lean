/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.DegreeBounds
public import LeanPool.KalaiD5.Counting.SimplexFaces
public import LeanPool.KalaiD5.LocalGeometry.IncidenceLabels
public import LeanPool.KalaiD5.Rigidity.Induced

/-!
# Vertices meeting only triangles, at nine vertices

Let `X` be a four-polytope with `f_0 = 9` vertices and `f_1 = 21` edges, and `w` a vertex all of
whose
`2`-faces are triangles.  Put `d = deg w`, `N` for the neighbours of `w`, `M` for the remaining
vertices and `r = |M| = 8 - d`.  Counting ordered pairs `(x, y)` with `[x, y]` an edge:
* `3 d ≤ 2 t_w` (`natCard_twoFaces_mem_eq`, `degreeExcess_le_two_mul_facetExcess`), with `t_w` the
  number of `2`-faces through `w`;
* `2 t_w ≤ #{(x, y) ∈ N × N | [x, y] edge}`: each triangle `{w, a, b}` contributes `(a, b)` and
`(b, a)`
  (`isEdge_of_ncard_extremePoints_eq`, `isEdge_face_iff`, `PolytopeSet.eq_of_extremePoints_eq`);
* the edge pairs split by the partition `{w} ⊔ N ⊔ M` of the vertices, and the vertices of `M` have
  degree at least `4` (`finrank_le_natCard_edges_mem`) and at most `r (r - 1)` ordered pairs lie
  in `M`.

The final inequality `(d - 6)² ≥ 2` leaves `d ∈ {4, 8}`.  The main result is
`PolytopeSet.natCard_edges_mem_eq_four_or_eight`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Counting ordered edge pairs -/

open scoped Classical in
/-- The number of ordered pairs `(x, y) ∈ A × B` with `[x, y]` an edge of `X`. -/
private noncomputable def edgePairs (X : Set E) (A B : Finset E) : ℕ :=
  ((A ×ˢ B).filter fun p ↦ IsEdge X p.1 p.2).card

open scoped Classical in
private theorem edgePairs_eq_sum (A B : Finset E) :
    edgePairs X A B = ∑ x ∈ A, (B.filter (IsEdge X x)).card := by
  simp only [edgePairs, Finset.card_filter, Finset.sum_product]

open scoped Classical in
private theorem edgePairs_union_left {A A' : Finset E} (h : Disjoint A A') (B : Finset E) :
    edgePairs X (A ∪ A') B = edgePairs X A B + edgePairs X A' B := by
  rw [edgePairs_eq_sum, edgePairs_eq_sum, edgePairs_eq_sum, Finset.sum_union h]

open scoped Classical in
private theorem edgePairs_union_right {B B' : Finset E} (h : Disjoint B B') (A : Finset E) :
    edgePairs X A (B ∪ B') = edgePairs X A B + edgePairs X A B' := by
  rw [edgePairs_eq_sum, edgePairs_eq_sum, edgePairs_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

open scoped Classical in
private theorem edgePairs_comm (A B : Finset E) : edgePairs X A B = edgePairs X B A := by
  refine Finset.card_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h ⊢
    exact ⟨⟨h.1.2, h.1.1⟩, h.2.symm⟩
  · rintro ⟨x, y⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h ⊢
    exact ⟨⟨h.1.2, h.1.1⟩, h.2.symm⟩
  · exact fun p _ ↦ p.swap_swap
  · exact fun p _ ↦ p.swap_swap

open scoped Classical in
private theorem edgePairs_self_add_le (A : Finset E) :
    edgePairs X A A + A.card ≤ A.card * A.card := by
  have h : edgePairs X A A ≤ A.offDiag.card := by
    refine Finset.card_le_card fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact Finset.mem_offDiag.2 ⟨hp.1.1, hp.1.2, (isEdge_iff_isFaceOf_segment.1 hp.2).1⟩
  rw [Finset.offDiag_card] at h
  have : A.card ≤ A.card * A.card := Nat.le_mul_self _
  omega

/-! ### The edges at a vertex -/

namespace PolytopeSet

open scoped Classical in
/-- The number of edges at a vertex `x` is the number of vertices adjacent to `x`. -/
private theorem natCard_edges_mem_eq_card_filter (hX : PolytopeSet X) {x : E}
    (hx : x ∈ extremePoints ℝ X) :
    Nat.card {K : Face X // K.rank = 2 ∧ x ∈ (K : Set E)} =
      (hX.extremePoints_finite.toFinset.filter (IsEdge X x)).card := by
  rw [hX.natCard_edges_mem_eq_ncard_isEdge hx, ← Set.ncard_coe_finset]
  congr 1
  ext y
  simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨h.mem_extremePoints_right, h⟩, fun h ↦ h.2⟩

/-- A `2`-face through the vertex `w` with three vertices is a triangle `{w, a, b}` whose three
sides are edges of `X`. -/
private theorem exists_triangle (hX : PolytopeSet X) {w : E} (hw : w ∈ extremePoints ℝ X)
    {C : Face X} (hC : C.rank = 3) (hwC : w ∈ (C : Set E))
    (h3 : (extremePoints ℝ (C : Set E)).ncard = 3) :
    ∃ a b : E, a ≠ b ∧ a ≠ w ∧ b ≠ w ∧ extremePoints ℝ (C : Set E) = {w, a, b} ∧
      IsEdge X w a ∧ IsEdge X w b ∧ IsEdge X a b := by
  have hCpoly : PolytopeSet (C : Set E) := C.isFaceOf.polytopeSet hX
  have hext : extremePoints ℝ (C : Set E) = (C : Set E) ∩ extremePoints ℝ X :=
    C.isFaceOf.extremePoints_eq
  have hwC' : w ∈ extremePoints ℝ (C : Set E) := hext ▸ ⟨hwC, hw⟩
  have hrank := C.rank_eq_finrank_vectorSpan_add_one ⟨w, hwC⟩
  have hn : (extremePoints ℝ (C : Set E)).ncard = finrank ℝ (vectorSpan ℝ (C : Set E)) + 1 := by
    omega
  have hdiff : (extremePoints ℝ (C : Set E) \ {w}).ncard = 2 := by
    rw [Set.ncard_sdiff_singleton_of_mem hwC', h3]
  obtain ⟨a, b, hab, hs⟩ := Set.ncard_eq_two.1 hdiff
  have ha : a ∈ extremePoints ℝ (C : Set E) \ {w} := hs ▸ Or.inl rfl
  have hb : b ∈ extremePoints ℝ (C : Set E) \ {w} := hs ▸ Or.inr rfl
  have hset : extremePoints ℝ (C : Set E) = {w, a, b} := by
    ext x
    constructor
    · intro hx
      by_cases hxw : x = w
      · exact Or.inl hxw
      · have : x ∈ extremePoints ℝ (C : Set E) \ {w} := ⟨hx, hxw⟩
        rw [hs] at this
        exact Or.inr this
    · rintro (rfl | rfl | rfl)
      exacts [hwC', ha.1, hb.1]
  have hedge : ∀ x y, x ∈ extremePoints ℝ (C : Set E) → y ∈ extremePoints ℝ (C : Set E) →
      x ≠ y → IsEdge X x y := fun x y hx hy hxy ↦
    (isEdge_face_iff C (hext ▸ hx).1 (hext ▸ hy).1).1
      (hCpoly.isEdge_of_ncard_extremePoints_eq hn hx hy hxy)
  exact ⟨a, b, hab, ha.2, hb.2, hset, hedge _ _ hwC' ha.1 (Ne.symm ha.2),
    hedge _ _ hwC' hb.1 (Ne.symm hb.2), hedge _ _ ha.1 hb.1 hab⟩

/-- **The nine triangle degree lemma**: let `X` be a four-polytope with `9` vertices and `21`
edges, and
let `w` be a vertex such that every `2`-face of `X` through `w` is a triangle.  Then `w` lies in
exactly `4` or `8` edges.

Proof by counting ordered edge pairs over the partition `{w} ⊔ N ⊔ M` of the vertices (`N` the
neighbours of `w`): `3 d ≤ 2 t_w ≤ #(edge pairs in N × N)`, while the pairs meeting `M` number at
least `8 r - r (r - 1)` for `r = 8 - d`; this gives `(d - 6)² ≥ 2`. -/
theorem natCard_edges_mem_eq_four_or_eight (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h9 : (extremePoints ℝ X).ncard = 9)
    (h21 : Nat.card {K : Face X // K.rank = 2} = 21) {w : E} (hw : w ∈ extremePoints ℝ X)
    (htri : ∀ C : Face X, C.rank = 3 → w ∈ (C : Set E) →
      (extremePoints ℝ (C : Set E)).ncard = 3) :
    Nat.card {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)} = 4 ∨
      Nat.card {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)} = 8 := by
  classical
  set V := hX.extremePoints_finite.toFinset with hV
  have hmemV : ∀ x, x ∈ V ↔ x ∈ extremePoints ℝ X := fun x ↦ by simp [hV]
  have hVcard : V.card = 9 := by
    rw [← h9, hV, Set.ncard_eq_toFinset_card _ hX.extremePoints_finite]
  have hwV : w ∈ V := (hmemV w).2 hw
  have hdeg : ∀ x ∈ V, Nat.card {K : Face X // K.rank = 2 ∧ x ∈ (K : Set E)} =
      (V.filter (IsEdge X x)).card := fun x hx ↦
    hX.natCard_edges_mem_eq_card_filter ((hmemV x).1 hx)
  -- the partition of the vertices
  set N := V.filter (IsEdge X w) with hN
  set M := V \ insert w N with hM
  have hwN : w ∉ N := fun h ↦ (isEdge_iff_isFaceOf_segment.1 (Finset.mem_filter.1 h).2).1 rfl
  have hNV : N ⊆ V := Finset.filter_subset _ _
  have hsplit : {w} ∪ N ∪ M = V := by
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, hM, Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ((rfl | h) | h)
      exacts [hwV, hNV h, h.1]
    · intro h
      tauto
  have hd0 : Disjoint ({w} : Finset E) N := Finset.disjoint_singleton_left.2 hwN
  have hd1 : Disjoint ({w} ∪ N) M := by
    rw [Finset.disjoint_left]
    intro x hx hxM
    refine (Finset.mem_sdiff.1 hxM).2 ?_
    simp only [Finset.mem_union, Finset.mem_singleton] at hx
    exact Finset.mem_insert.2 hx
  have hdN : Disjoint N M := by
    rw [Finset.disjoint_left]
    intro x hx hxM
    exact (Finset.mem_sdiff.1 hxM).2 (Finset.mem_insert_of_mem hx)
  have hdwM : Disjoint ({w} : Finset E) M := Finset.disjoint_left.2 fun x hx hxM ↦
    (Finset.mem_sdiff.1 hxM).2 (by rw [Finset.mem_singleton.1 hx]; exact Finset.mem_insert_self _ _)
  have hVc : 1 + N.card + M.card = 9 := by
    rw [← hVcard, ← hsplit, Finset.card_union_of_disjoint hd1,
      Finset.card_union_of_disjoint hd0, Finset.card_singleton]
  have hdw : Nat.card {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)} = N.card := hdeg w hwV
  -- edge pair counts
  have hE : edgePairs X V V = 42 := by
    rw [edgePairs_eq_sum, ← Finset.sum_congr rfl fun x hx ↦ hdeg x hx]
    have := hX.sum_natCard_edges_mem
    rw [h21] at this
    exact this
  have hleft : ∀ B : Finset E, edgePairs X V B =
      edgePairs X {w} B + edgePairs X N B + edgePairs X M B := fun B ↦ by
    rw [← edgePairs_union_left hd0, ← edgePairs_union_left hd1, hsplit]
  have hright : ∀ A : Finset E, edgePairs X A V =
      edgePairs X A {w} + edgePairs X A N + edgePairs X A M := fun A ↦ by
    rw [← edgePairs_union_right hd0, ← edgePairs_union_right hd1, hsplit]
  have hwV' : edgePairs X {w} V = N.card := by
    rw [edgePairs_eq_sum, Finset.sum_singleton]
  have hNw : edgePairs X N {w} = N.card := by
    rw [edgePairs_eq_sum]
    conv_rhs => rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have : IsEdge X x w := (Finset.mem_filter.1 hx).2.symm
    rw [Finset.filter_true_of_mem (fun y hy ↦ by rw [Finset.mem_singleton.1 hy]; exact this)]
    rfl
  have hMw : edgePairs X M {w} = 0 := by
    rw [edgePairs_eq_sum]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy hxy
    rw [Finset.mem_singleton.1 hy] at hxy
    exact (Finset.mem_sdiff.1 hx).2
      (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hx).1, hxy.symm⟩))
  have hMV : 4 * M.card ≤ edgePairs X M V := by
    rw [edgePairs_eq_sum]
    have := Finset.card_nsmul_le_sum M (fun x ↦ (V.filter (IsEdge X x)).card) 4 fun x hx ↦ by
      have := hX.finrank_le_natCard_edges_mem ((hmemV x).1 (Finset.mem_sdiff.1 hx).1)
      rw [hdeg x (Finset.mem_sdiff.1 hx).1, h4] at this
      exact this
    simpa [mul_comm] using this
  have hMM := edgePairs_self_add_le (X := X) M
  -- triangles
  have h1 : (3 * N.card : ℤ) ≤ 2 * Nat.card {G : Face X // G.rank = 3 ∧ w ∈ (G : Set E)} := by
    have ht := hX.natCard_twoFaces_mem_eq h4 hw
    have hle := hX.degreeExcess_le_two_mul_facetExcess h4 hw
    have hα : degreeExcess X w = (N.card : ℤ) - 4 := by rw [degreeExcess, hdw]
    omega
  have h2 : 2 * Nat.card {G : Face X // G.rank = 3 ∧ w ∈ (G : Set E)} ≤ edgePairs X N N := by
    have hT := fun C : {G : Face X // G.rank = 3 ∧ w ∈ (G : Set E)} ↦
      exists_triangle hX hw C.property.1 C.property.2 (htri C.val C.property.1 C.property.2)
    choose a b hab haw hbw hext hwa hwb hab' using hT
    let f : {G : Face X // G.rank = 3 ∧ w ∈ (G : Set E)} × Bool → E × E :=
      fun p ↦ if p.2 then (a p.1, b p.1) else (b p.1, a p.1)
    have hfext : ∀ p, extremePoints ℝ (p.1.val : Set E) = {w, (f p).1, (f p).2} := by
      rintro ⟨C, i⟩
      cases i
      · simp only [f, Bool.false_eq_true, ite_false, hext C]
        rw [Set.pair_comm]
      · simp [f, hext C]
    have haN : ∀ C, a C ∈ N := fun C ↦
      Finset.mem_filter.2 ⟨(hmemV _).2 (hwa C).mem_extremePoints_right, hwa C⟩
    have hbN : ∀ C, b C ∈ N := fun C ↦
      Finset.mem_filter.2 ⟨(hmemV _).2 (hwb C).mem_extremePoints_right, hwb C⟩
    have hmaps : ∀ p ∈ (Set.univ : Set _),
        f p ∈ (((N ×ˢ N).filter fun q ↦ IsEdge X q.1 q.2 : Finset (E × E)) : Set (E × E)) := by
      rintro ⟨C, i⟩ -
      cases i
      · simp only [f, Bool.false_eq_true, ite_false, Finset.coe_filter, Finset.mem_product,
          Set.mem_ofPred_eq]
        exact ⟨⟨hbN C, haN C⟩, (hab' C).symm⟩
      · simp only [f, ite_true, Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq]
        exact ⟨⟨haN C, hbN C⟩, hab' C⟩
    have hinj : Set.InjOn f Set.univ := by
      rintro ⟨C, i⟩ - ⟨C', j⟩ - hpq
      have hpoly : ∀ G : Face X, PolytopeSet (G : Set E) := fun G ↦ G.isFaceOf.polytopeSet hX
      have hCC : C = C' := Subtype.ext (SetLike.coe_injective
        ((hpoly C.val).eq_of_extremePoints_eq (hpoly C'.val)
          (by rw [hfext (C, i), hfext (C', j), hpq])))
      subst hCC
      cases i <;> cases j <;> simp only [f, Bool.false_eq_true, ite_false, ite_true,
        Prod.mk.injEq] at hpq
      · rfl
      · exact ((hab C).symm hpq.1).elim
      · exact (hab C hpq.1).elim
      · rfl
    have := Set.ncard_le_ncard_of_injOn f hmaps hinj (Finset.finite_toSet _)
    rw [Set.ncard_univ, Set.ncard_coe_finset, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
      Fintype.card_bool, mul_comm] at this
    exact this
  have h1' : 3 * N.card ≤ 2 * Nat.card {G : Face X // G.rank = 3 ∧ w ∈ (G : Set E)} := by
    exact_mod_cast h1
  have hd4 : 4 ≤ N.card := by
    have := hX.finrank_le_natCard_edges_mem hw
    rwa [hdw, h4] at this
  rw [hdw]
  have e1 := hleft V
  have e2 := hright N
  have e3 := hright M
  have e4 := edgePairs_comm (X := X) N M
  have hr : M.card = 8 - N.card := by omega
  rw [hr] at hMV hMM
  generalize N.card = d at *
  have hd8 : d ≤ 8 := by omega
  interval_cases d <;> omega

end PolytopeSet

end KalaiD5
