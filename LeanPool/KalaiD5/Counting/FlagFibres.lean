/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.FaceInputs
public import LeanPool.KalaiD5.Geometry.FaceInterval

/-!
# Counting maps and fibres for flags

Flags get no new definition. A flag of type `{i < j}`
of `X` is an element of
`{p : Face X × Face X // p.1.rank = i + 1 ∧ p.2.rank = j + 1 ∧ p.1 ≤ p.2}`, a flag of type
`{i < j < k}` is an element of the analogous subtype of `Face X × Face X × Face X`, and `f_S` is
the `Nat.card` of that subtype. Members are actual faces, ordered by inclusion. Write
`d = finrank ℝ (vectorSpan ℝ X)`; dimensions are written `k + 2`, so no natural subtraction occurs.

* (a) `PolytopeSet.natCard_flag_pair_eq_finsum`: `(H, G) ↦ G`, fibre the faces of `G` of rank
  `i + 1`, so `f_{ij}(X) = ∑_{rk G = j + 1} f_i(G)`.
* (b) `PolytopeSet.natCard_facets_ge_ridge`: a ridge lies in exactly two facets (the diamond
  property `Face.ncard_Ioo_eq_two`); `PolytopeSet.natCard_flag_ridge_facet`: `(R, F) ↦ R`, so
  `f_{d-2,d-1} = 2 f_{d-2}`. `PolytopeSet.eq_or_eq_of_ridge_le` ): a
  ridge below two distinct facets lies in no third facet, as it lies in exactly two.
* (c) `PolytopeSet.natCard_flag_vertex_edge`: `(v, e) ↦ e`, every edge has exactly two vertices
  (the diamond for `∅ ≤ e`), so `f_{01} = 2 f_1`.
* (d) `PolytopeSet.natCard_flag_vertex_edge_face`: `(v, e, F) ↦ (e, F)`, fibre the vertices of `e`;
  `PolytopeSet.natCard_flag_vertex_ridge_facet`: `(v, R, F) ↦ (v, R)`, fibre the facets
  containing `R`.

Each count goes through `natCard_eq_finsum_fiber` or `natCard_eq_mul_of_fiber`, which state the
counting map and its fibres explicitly. Everything is general: no topology, and dimension enters
only through the stated hypotheses.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Counting through the fibres of a map -/

/-- The cardinality of a finite type is the sum of the cardinalities of the fibres of any map
`f : α → β` to a finite type. -/
private theorem natCard_eq_finsum_fiber {α β : Type*} [Finite α] [Finite β] (f : α → β) :
    Nat.card α = ∑ᶠ b : β, Nat.card {a // f a = b} := by
  have := Fintype.ofFinite β
  rw [finsum_eq_sum_of_fintype, ← Nat.card_sigma]
  exact Nat.card_congr (Equiv.sigmaFiberEquiv f).symm

/-- If every fibre of `f : α → β` has `n` elements, then `|α| = n |β|`. -/
private theorem natCard_eq_mul_of_fiber {α β : Type*} [Finite α] [Finite β] (f : α → β) (n : ℕ)
    (hf : ∀ b, Nat.card {a // f a = b} = n) : Nat.card α = n * Nat.card β := by
  have := Fintype.ofFinite β
  rw [natCard_eq_finsum_fiber f, finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun b _ ↦ hf b,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card, mul_comm]

/-! ### The diamond in counting form -/

namespace Face

/-- The diamond property `Face.ncard_Ioo_eq_two` as a count: if `F ≤ G` and
`rk G = rk F + 2`, exactly two faces `H` with `F ≤ H ≤ G` have rank `rk F + 1`. -/
private theorem natCard_between_eq_two (hX : PolytopeSet X) {F G : Face X} (hFG : F ≤ G)
    (hr : G.rank = F.rank + 2) :
    Nat.card {H : Face X // F ≤ H ∧ H ≤ G ∧ H.rank = F.rank + 1} = 2 := by
  obtain ⟨h2, hmid⟩ := ncard_Ioo_eq_two hX hFG hr
  rw [← h2, ← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun H ↦ ?_)
  refine ⟨fun ⟨hFH, hHG, hH⟩ ↦ ⟨lt_of_le_of_ne hFH ?_, lt_of_le_of_ne hHG ?_⟩,
    fun hH ↦ ⟨hH.1.le, hH.2.le, hmid H hH⟩⟩
  · rintro rfl
    omega
  · rintro rfl
    omega

/-- The empty face has rank `0`. -/
private theorem rank_empty : (⟨∅, IsFaceOf.empty⟩ : Face X).rank = 0 :=
  (rank_eq_zero_iff _).2 rfl

/-- An edge `e` (a face of rank `2`) has exactly two vertices (faces of rank `1` contained in
`e`): the diamond for `∅ ≤ e`. -/
private theorem natCard_vertices_le_edge (hX : PolytopeSet X) {e : Face X} (he : e.rank = 2) :
    Nat.card {v : Face X // v ≤ e ∧ v.rank = 1} = 2 := by
  have h := natCard_between_eq_two hX (F := ⟨∅, IsFaceOf.empty⟩) (G := e)
    (fun _ h ↦ h.elim) (by rw [rank_empty, he])
  rw [rank_empty] at h
  rw [← h]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun v ↦
    ⟨fun hv ↦ ⟨fun _ h ↦ h.elim, hv⟩, fun hv ↦ hv.2⟩)

end Face

namespace PolytopeSet

/-- If `d = k + 2`, the whole polytope, as a face of itself, has rank `k + 3`. -/
private theorem rank_self_of_finrank_eq (hX : PolytopeSet X) {k : ℕ}
    (hd : Module.finrank ℝ (vectorSpan ℝ X) = k + 2) :
    (⟨X, IsFaceOf.self hX.convex⟩ : Face X).rank = k + 3 := by
  have hne : X.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    rw [vectorSpan_empty, finrank_bot] at hd
    omega
  rw [Face.rank_eq_finrank_vectorSpan_add_one _ hne]
  exact congrArg (· + 1) hd

/-! ### (a): `f_{ij}(X) = ∑_{rk G = j + 1} f_i(G)` -/

/-- The map `(H, G) ↦ G` sends the flags of type `{i < j}` to the faces
of rank `j + 1`, with fibre over `G` the faces of `G` of rank `i + 1`. Hence
`f_{ij}(X) = ∑_{rk G = j + 1} f_i(G)`. -/
theorem natCard_flag_pair_eq_finsum (hX : PolytopeSet X) (i j : ℕ) :
    Nat.card {p : Face X × Face X // p.1.rank = i + 1 ∧ p.2.rank = j + 1 ∧ p.1 ≤ p.2} =
      ∑ᶠ G : {G : Face X // G.rank = j + 1},
        Nat.card {H : Face (G : Set E) // H.rank = i + 1} := by
  have := hX.finite_face
  -- the counting map
  let f : {p : Face X × Face X // p.1.rank = i + 1 ∧ p.2.rank = j + 1 ∧ p.1 ≤ p.2} →
      {G : Face X // G.rank = j + 1} := fun p ↦ ⟨p.val.2, p.property.2.1⟩
  rw [natCard_eq_finsum_fiber f]
  refine finsum_congr fun G ↦ ?_
  -- its fibre over `G`
  rw [Face.natCard_rank_eq]
  refine Nat.card_congr
    { toFun := fun p ↦ ⟨p.val.val.1, p.val.property.2.2.trans_eq (congrArg Subtype.val p.property),
        p.val.property.1⟩
      invFun := fun H ↦ ⟨⟨(H.val, G.val), H.property.2, G.property, H.property.1⟩, rfl⟩
      left_inv := fun ⟨⟨⟨H, G'⟩, hp⟩, hG⟩ ↦ by subst hG; rfl
      right_inv := fun _ ↦ rfl }

/-! ### (b): every ridge lies in two facets -/

/-- The fibre: if `d = k + 2`, a ridge (a face of rank `k + 1`) lies in
exactly two facets (faces of rank `k + 2`). This is the diamond property
`Face.ncard_covers_eq_two_of_rank_add_two`. -/
theorem natCard_facets_ge_ridge (hX : PolytopeSet X) {k : ℕ}
    (hd : Module.finrank ℝ (vectorSpan ℝ X) = k + 2) (R : Face X) (hR : R.rank = k + 1) :
    Nat.card {F : Face X // R ≤ F ∧ F.rank = k + 2} = 2 := by
  have h := Face.natCard_between_eq_two hX (F := R) (G := ⟨X, IsFaceOf.self hX.convex⟩)
    (fun _ h ↦ R.isFaceOf.isExtreme.subset h) (by rw [rank_self_of_finrank_eq hX hd, hR])
  rw [hR] at h
  refine (Nat.card_congr (Equiv.subtypeEquivRight fun F ↦ ?_)).trans h
  exact ⟨fun hF ↦ ⟨hF.1, fun _ h ↦ F.isFaceOf.isExtreme.subset h, hF.2⟩, fun hF ↦ ⟨hF.1, hF.2.2⟩⟩

/-- A type with two elements has no three distinct elements. -/
private theorem false_of_natCard_eq_two {α : Type*} (h : Nat.card α = 2) {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  obtain ⟨u, v, -, huv⟩ := Nat.card_eq_two_iff.1 h
  have hmem : ∀ z : α, z = u ∨ z = v := fun z ↦ by
    have : z ∈ ({u, v} : Set α) := huv ▸ mem_univ z
    exact this
  rcases hmem a with rfl | rfl <;> rcases hmem b with rfl | rfl <;> rcases hmem c with rfl | rfl <;>
    first | exact hab rfl | exact hac rfl | exact hbc rfl

open Module in
/-- In a polytope of dimension
`k + 2`, a ridge `C` (rank `k + 1`) below two distinct facets `Q₁ ≠ Q₂` lies in no other facet,
as it lies in exactly two (`natCard_facets_ge_ridge`). -/
theorem eq_or_eq_of_ridge_le (hX : PolytopeSet X) {k : ℕ}
    (hd : finrank ℝ (vectorSpan ℝ X) = k + 2) {C Q₁ Q₂ R : Face X} (hC : C.rank = k + 1)
    (hQ₁ : Q₁.rank = k + 2) (hQ₂ : Q₂.rank = k + 2) (hne : Q₁ ≠ Q₂) (hC₁ : C ≤ Q₁)
    (hC₂ : C ≤ Q₂) (hR : R.rank = k + 2) (hCR : C ≤ R) : R = Q₁ ∨ R = Q₂ := by
  by_contra! h
  exact false_of_natCard_eq_two (natCard_facets_ge_ridge hX hd C hC)
    (a := ⟨Q₁, hC₁, hQ₁⟩) (b := ⟨Q₂, hC₂, hQ₂⟩) (c := ⟨R, hCR, hR⟩)
    (fun h' ↦ hne (congrArg Subtype.val h')) (fun h' ↦ h.1 (congrArg Subtype.val h').symm)
    (fun h' ↦ h.2 (congrArg Subtype.val h').symm)

/-- If `d = k + 2`, the map `(R, F) ↦ R` sends the ridge–facet flags to
the ridges, and each fibre has two elements (`natCard_facets_ge_ridge`). Hence
`f_{d-2,d-1}(X) = 2 f_{d-2}(X)`. -/
theorem natCard_flag_ridge_facet (hX : PolytopeSet X) {k : ℕ}
    (hd : Module.finrank ℝ (vectorSpan ℝ X) = k + 2) :
    Nat.card {p : Face X × Face X // p.1.rank = k + 1 ∧ p.2.rank = k + 2 ∧ p.1 ≤ p.2} =
      2 * Nat.card {R : Face X // R.rank = k + 1} := by
  have := hX.finite_face
  -- the counting map
  let f : {p : Face X × Face X // p.1.rank = k + 1 ∧ p.2.rank = k + 2 ∧ p.1 ≤ p.2} →
      {R : Face X // R.rank = k + 1} := fun p ↦ ⟨p.val.1, p.property.1⟩
  refine natCard_eq_mul_of_fiber f 2 fun R ↦ ?_
  -- its fibre over `R`: the facets containing `R`
  refine (Nat.card_congr ?_).trans (natCard_facets_ge_ridge hX hd R.val R.property)
  exact
    { toFun := fun p ↦ ⟨p.val.val.2,
        (congrArg Subtype.val p.property).symm.trans_le p.val.property.2.2, p.val.property.2.1⟩
      invFun := fun F ↦ ⟨⟨(R.val, F.val), R.property, F.property.2, F.property.1⟩, rfl⟩
      left_inv := fun ⟨⟨⟨R', F⟩, hp⟩, hR⟩ ↦ by subst hR; rfl
      right_inv := fun _ ↦ rfl }

/-! ### (c): every edge has two vertices -/

/-- The map `(v, e) ↦ e` sends the vertex–edge flags to the edges, and
each fibre has two elements, the two vertices of `e`. Hence `f_{01}(X) = 2 f_1(X)`. -/
theorem natCard_flag_vertex_edge (hX : PolytopeSet X) :
    Nat.card {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = 2 ∧ p.1 ≤ p.2} =
      2 * Nat.card {e : Face X // e.rank = 2} := by
  have := hX.finite_face
  -- the counting map
  let f : {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = 2 ∧ p.1 ≤ p.2} →
      {e : Face X // e.rank = 2} := fun p ↦ ⟨p.val.2, p.property.2.1⟩
  refine natCard_eq_mul_of_fiber f 2 fun e ↦ ?_
  -- its fibre over `e`: the vertices of `e`
  refine (Nat.card_congr ?_).trans (Face.natCard_vertices_le_edge hX e.property)
  exact
    { toFun := fun p ↦ ⟨p.val.val.1, p.val.property.2.2.trans_eq (congrArg Subtype.val p.property),
        p.val.property.1⟩
      invFun := fun v ↦ ⟨⟨(v.val, e.val), v.property.2, e.property, v.property.1⟩, rfl⟩
      left_inv := fun ⟨⟨⟨v, e'⟩, hp⟩, he⟩ ↦ by subst he; rfl
      right_inv := fun _ ↦ rfl }

/-! ### (d): flags of three faces -/

/-- The map `(v, e, F) ↦ (e, F)` sends the triples
(vertex, edge, face of rank `n`) to the pairs (edge, face of rank `n`), and the fibre over `(e, F)`
is the set of the two vertices of `e`, all of which lie in `F`. For `n = d` this is
`f_{0,1,d-1}(X) = 2 f_{1,d-1}(X)`. No dimension hypothesis is needed. -/
theorem natCard_flag_vertex_edge_face (hX : PolytopeSet X) (n : ℕ) :
    Nat.card {t : Face X × Face X × Face X // t.1.rank = 1 ∧ t.2.1.rank = 2 ∧ t.2.2.rank = n ∧
        t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} =
      2 * Nat.card {p : Face X × Face X // p.1.rank = 2 ∧ p.2.rank = n ∧ p.1 ≤ p.2} := by
  have := hX.finite_face
  -- the counting map
  let f : {t : Face X × Face X × Face X // t.1.rank = 1 ∧ t.2.1.rank = 2 ∧ t.2.2.rank = n ∧
        t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} →
      {p : Face X × Face X // p.1.rank = 2 ∧ p.2.rank = n ∧ p.1 ≤ p.2} :=
    fun t ↦ ⟨t.val.2, t.property.2.1, t.property.2.2.1, t.property.2.2.2.2⟩
  refine natCard_eq_mul_of_fiber f 2 fun p ↦ ?_
  -- its fibre over `(e, F)`: the vertices of `e`
  refine (Nat.card_congr ?_).trans (Face.natCard_vertices_le_edge hX p.property.1)
  exact
    { toFun := fun t ↦ ⟨t.val.val.1,
        t.val.property.2.2.2.1.trans_eq (congrArg (fun q ↦ q.val.1) t.property), t.val.property.1⟩
      invFun := fun v ↦ ⟨⟨(v.val, p.val), v.property.2, p.property.1, p.property.2.1, v.property.1,
          p.property.2.2⟩, rfl⟩
      left_inv := fun ⟨⟨⟨v, p'⟩, ht⟩, hp⟩ ↦ by subst hp; rfl
      right_inv := fun _ ↦ rfl }

/-- If `d = k + 2`, the map `(v, R, F) ↦ (v, R)` sends the
vertex–ridge–facet flags to the vertex–ridge flags, and the fibre over `(v, R)` is the set of the
two facets containing `R` (`natCard_facets_ge_ridge`), all of which contain `v`. Hence
`f_{0,d-2,d-1}(X) = 2 f_{0,d-2}(X)`. -/
theorem natCard_flag_vertex_ridge_facet (hX : PolytopeSet X) {k : ℕ}
    (hd : Module.finrank ℝ (vectorSpan ℝ X) = k + 2) :
    Nat.card {t : Face X × Face X × Face X // t.1.rank = 1 ∧ t.2.1.rank = k + 1 ∧
        t.2.2.rank = k + 2 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} =
      2 * Nat.card {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = k + 1 ∧ p.1 ≤ p.2} := by
  have := hX.finite_face
  -- the counting map
  let f : {t : Face X × Face X × Face X // t.1.rank = 1 ∧ t.2.1.rank = k + 1 ∧
        t.2.2.rank = k + 2 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} →
      {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = k + 1 ∧ p.1 ≤ p.2} :=
    fun t ↦ ⟨(t.val.1, t.val.2.1), t.property.1, t.property.2.1, t.property.2.2.2.1⟩
  refine natCard_eq_mul_of_fiber f 2 fun p ↦ ?_
  -- its fibre over `(v, R)`: the facets containing `R`
  refine (Nat.card_congr ?_).trans (natCard_facets_ge_ridge hX hd p.val.2 p.property.2.1)
  exact
    { toFun := fun t ↦ ⟨t.val.val.2.2,
        (congrArg (fun q ↦ q.val.2) t.property).symm.trans_le t.val.property.2.2.2.2,
            t.val.property.2.2.1⟩
      invFun := fun F ↦ ⟨⟨(p.val.1, p.val.2, F.val), p.property.1, p.property.2.1, F.property.2,
          p.property.2.2, F.property.1⟩, rfl⟩
      left_inv := fun ⟨⟨⟨v, R, F⟩, ht⟩, hp⟩ ↦ by subst hp; rfl
      right_inv := fun _ ↦ rfl }

end PolytopeSet

end KalaiD5
