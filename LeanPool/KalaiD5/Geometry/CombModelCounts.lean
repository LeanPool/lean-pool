/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.LowDimEuler
public import LeanPool.KalaiD5.Geometry.CombModels
public import LeanPool.KalaiD5.Geometry.SimplexFaces

/-!
# Dimensions, vertices, facets and incidences of the pyramid–product models

`V`, `E`, `F` are real vector spaces without finite-dimensionality hypotheses.

* `finrank_vectorSpan_pyrModel`, `ncard_extremePoints_pyrModel`, `natCard_facets_pyrModel`: the
  dimension, the number of vertices and the number of facets of `pyrModel h B`, read off the
  order isomorphism `Face (pyrModel h B) ≃o Face B × (Fin h → Bool)` of `pyrModel_orderIso`
  in which the rank of `(K, ε)` is `rk K + #{j | ε j}`. The face `pyrModel h B` itself
  goes to `(B, (1, …, 1))`, so `rk = dim + 1` gives the dimension. A face of rank `1` is `(K, 0)`
  with `rk K = 1` or `(∅, e_j)`; a face of rank `dim` is `(K, 1)` with `K` a facet of `B`, or
  `(B, 1 - e_j)`. The count of vertices needs no nonemptiness: for `B = ∅` the model is the hull
  of the `h` apices.
* `extremePoints_simplexModel_prod`, `finrank_vectorSpan_simplexModel_prod`: the vertices of
  `Δ_p × Δ_q` are the products of vertices (mathlib's `extremePoints_prod`, with the vertices of a
  simplex from `exists_orderIso_finset_closedInterior`), and the dimension is `p + q`
  (`vectorSpan_prod_eq`).
* `exists_facetEquiv_simplexModel_prod`: for `p, q ≥ 1` the facets of `Δ_p × Δ_q` are the
  `p + q + 2` faces `(Δ_p minus the vertex i) × Δ_q` and `Δ_p × (Δ_q minus the vertex j)`, with
  the incidences with vertices recorded. By `nonemptyFaceProdEquiv` a facet is a product
  `K × L` of nonempty faces with `rk K + rk L = p + q + 1` (`Face.rank_prod_add_one`), so one of
  the factors is the whole simplex and the other has rank one less than the full rank; the faces
  of a simplex are the subsets of its vertices (`exists_orderIso_finset_closedInterior`).
* `finrank_vectorSpan_pyrModel_simplexModel_prod`, `ncard_extremePoints_pyrModel_simplexModel_prod`,
  `natCard_facets_pyrModel_simplexModel_prod`: the counts `p + q + h`, `(p + 1) (q + 1) + h` and
  `p + q + h + 2` for `pyrModel h (Δ_p × Δ_q)`.
* `combEquiv_pyrModel_zero`, `CombEquiv.pyrModel`, `combEquiv_prod_comm`: transfers of
  combinatorial type, from `pyrModel_orderIso` and from the affine isomorphism `Prod.swap`
  (`combEquiv_image_of_injective`).

Everything here is general: no reference to the dimension-five ambient space.
-/

@[expose] public section

open Set Module

namespace KalaiD5

/-! ### The iterated pyramid: counts -/

section Pyramid

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The number of coordinates equal to `true`. -/
private def cnt {h : ℕ} (ε : Fin h → Bool) : ℕ := (Finset.univ.filter fun j ↦ ε j = true).card

/-- The empty face. -/
private def Face.bot (X : Set V) : Face X := ⟨∅, IsFaceOf.empty⟩

/-- The face `X` of a convex set `X`. -/
private def Face.top {X : Set V} (hX : Convex ℝ X) : Face X := ⟨X, IsFaceOf.self hX⟩

private theorem Face.le_top {X : Set V} (hX : Convex ℝ X) (G : Face X) : G ≤ Face.top hX :=
  G.isFaceOf.isExtreme.subset

/-- An order isomorphism `Face X ≃o Face B × (Fin h → Bool)` sends the face `X` to `(B, 1)`. -/
private theorem orderIso_top {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E} {B : Set V}
    (hX : Convex ℝ X) (hB : Convex ℝ B) {h : ℕ} (e : Face X ≃o Face B × (Fin h → Bool)) :
    e (Face.top hX) = (Face.top hB, fun _ ↦ true) := by
  refine le_antisymm (Prod.le_def.2 ⟨Face.le_top hB _, fun j ↦ le_top⟩) ?_
  rw [← e.symm_apply_le]
  exact Face.le_top hX _

private theorem card_filter_eq_cnt {h : ℕ} (ε : Fin h → Bool) :
    cnt ε + (Finset.univ.filter fun j ↦ ¬ ε j = true).card = h := by
  rw [cnt, Finset.card_filter_add_card_filter_not (fun j ↦ ε j = true)]
  simp

private theorem cnt_le {h : ℕ} (ε : Fin h → Bool) : cnt ε ≤ h := by
  have := card_filter_eq_cnt ε
  omega

/-- The dimension of the `h`-fold pyramid over a nonempty polytope `B` is `dim B + h`. -/
theorem finrank_vectorSpan_pyrModel {B : Set V} (hB : PolytopeSet B) (hne : B.Nonempty) (h : ℕ) :
    finrank ℝ (vectorSpan ℝ (pyrModel h B)) = finrank ℝ (vectorSpan ℝ B) + h := by
  obtain ⟨e, he⟩ := pyrModel_orderIso hB h
  have hX := polytopeSet_pyrModel hB h
  have hXne : (pyrModel h B).Nonempty := by
    obtain ⟨b, hb⟩ := hne
    exact ⟨(b, 0), subset_convexHull ℝ _ (Or.inl ⟨b, hb, rfl⟩)⟩
  have h1 := he (Face.top hX.convex)
  rw [orderIso_top hX.convex hB.convex e] at h1
  have h0 : (Face.top hX.convex).rank = finrank ℝ (vectorSpan ℝ (pyrModel h B)) + 1 :=
    Face.rank_eq_finrank_vectorSpan_add_one _ hXne
  have h2 : (Face.top hB.convex).rank = finrank ℝ (vectorSpan ℝ B) + 1 :=
    Face.rank_eq_finrank_vectorSpan_add_one _ hne
  simp only [h2] at h1
  simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin] at h1
  omega

/-- The poset of faces of rank `n` of `X` is counted through an order isomorphism
`Face X ≃o Face B × (Fin h → Bool)` with `rk (K, ε) = rk K + #ε`. -/
private theorem natCard_rank_eq_of_orderIso {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}
    {B : Set V} {h : ℕ} (e : Face X ≃o Face B × (Fin h → Bool))
    (he : ∀ G, G.rank = (e G).1.rank + cnt (e G).2) (n : ℕ) :
    Nat.card {G : Face X // G.rank = n} =
      Nat.card {p : Face B × (Fin h → Bool) // p.1.rank + cnt p.2 = n} :=
  Nat.card_congr (e.toEquiv.subtypeEquiv fun G ↦ by rw [he G]; rfl)

private theorem cnt_eq_zero_iff {h : ℕ} (ε : Fin h → Bool) : cnt ε = 0 ↔ ε = fun _ ↦ false := by
  simp [cnt, funext_iff]

private theorem cnt_eq_h_iff {h : ℕ} (ε : Fin h → Bool) : cnt ε = h ↔ ε = fun _ ↦ true := by
  have := card_filter_eq_cnt ε
  rw [show cnt ε = h ↔ (Finset.univ.filter fun j ↦ ¬ ε j = true).card = 0 by omega,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp [funext_iff]

private theorem cnt_single {h : ℕ} (j : Fin h) : cnt (fun i ↦ decide (i = j)) = 1 := by
  simp [cnt, Finset.filter_eq']

private theorem cnt_single_not {h : ℕ} (j : Fin h) : cnt (fun i ↦ decide (i ≠ j)) + 1 = h := by
  have := card_filter_eq_cnt (fun i ↦ decide (i ≠ j))
  have h1 : (Finset.univ.filter fun i : Fin h ↦ ¬ decide (i ≠ j) = true) = {j} := by
    ext i
    simp
  rw [h1, Finset.card_singleton] at this
  exact this

/-- If `cnt ε = 1` then `ε` is the indicator function of a single index. -/
private theorem exists_eq_single_of_cnt_eq_one {h : ℕ} {ε : Fin h → Bool} (hε : cnt ε = 1) :
    ∃ j, ε = fun i ↦ decide (i = j) := by
  obtain ⟨j, hj⟩ := Finset.card_eq_one.1 hε
  refine ⟨j, funext fun i ↦ ?_⟩
  have := Finset.ext_iff.1 hj i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at this
  by_cases hi : i = j <;> simp_all

/-- If `cnt ε + 1 = h` then `ε` is false at exactly one index. -/
private theorem exists_eq_single_not_of_cnt_add_one {h : ℕ} {ε : Fin h → Bool}
    (hε : cnt ε + 1 = h) : ∃ j, ε = fun i ↦ decide (i ≠ j) := by
  have := card_filter_eq_cnt ε
  obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (show (Finset.univ.filter fun j ↦ ¬ ε j = true).card = 1
    by omega)
  refine ⟨j, funext fun i ↦ ?_⟩
  have := Finset.ext_iff.1 hj i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at this
  by_cases hi : i = j <;> simp_all

/-- The faces of rank one of `Face B × {0, 1}^h` with the rank `rk K + #ε`: `(K, 0)` with `rk K = 1`
or `(∅, e_j)`. -/
private theorem natCard_rank_one_prod {B : Set V} (hB : PolytopeSet B) (h : ℕ) :
    Nat.card {p : Face B × (Fin h → Bool) // p.1.rank + cnt p.2 = 1} =
      Nat.card {K : Face B // K.rank = 1} + h := by
  have := hB.finite_face
  have hf : ∀ K : Face B, K.rank = 1 → (K, fun _ : Fin h ↦ false).1.rank + cnt (K, fun _ : Fin h ↦
      false).2 = 1 := fun K hK ↦ by simp [hK, (cnt_eq_zero_iff _).2 rfl]
  have hg : ∀ j : Fin h, ((Face.bot B), fun i : Fin h ↦ decide (i = j)).1.rank +
      cnt ((Face.bot B), fun i : Fin h ↦ decide (i = j)).2 = 1 := fun j ↦ by
    simp [cnt_single, (Face.rank_eq_zero_iff _).2 (rfl : ((Face.bot B : Face B) : Set V) = ∅)]
  let f : {K : Face B // K.rank = 1} ⊕ Fin h →
      {p : Face B × (Fin h → Bool) // p.1.rank + cnt p.2 = 1} :=
    Sum.elim (fun K ↦ ⟨(K.val, fun _ ↦ false), hf K.val K.property⟩)
      fun j ↦ ⟨(Face.bot B, fun i ↦ decide (i = j)), hg j⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro (K | j) (K' | j') hKK
      · simp only [f, Sum.elim_inl, Subtype.mk.injEq, Prod.mk.injEq] at hKK
        exact congrArg Sum.inl (Subtype.ext hKK.1)
      · simp only [f, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq, Prod.mk.injEq] at hKK
        simpa using congrFun hKK.2 j'
      · simp only [f, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq, Prod.mk.injEq] at hKK
        simpa using congrFun hKK.2 j
      · simp only [f, Sum.elim_inr, Subtype.mk.injEq, Prod.mk.injEq] at hKK
        have := congrFun hKK.2 j
        simp only [decide_true, true_eq_decide_iff] at this
        rw [this]
    · rintro ⟨⟨K, ε⟩, hp⟩
      simp only at hp
      by_cases h0 : cnt ε = 0
      · refine ⟨Sum.inl ⟨K, by omega⟩, Subtype.ext (Prod.ext rfl ?_)⟩
        exact ((cnt_eq_zero_iff ε).1 h0).symm
      · obtain ⟨j, rfl⟩ := exists_eq_single_of_cnt_eq_one (by omega : cnt ε = 1)
        have hK : K.rank = 0 := by omega
        refine ⟨Sum.inr j, Subtype.ext (Prod.ext ?_ rfl)⟩
        exact SetLike.coe_injective (by
          rw [(Face.rank_eq_zero_iff K).1 hK]
          rfl)
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_sum]
  simp

/-- The faces of rank `d` of `Face B × {0, 1}^h`, where `d = dim B`: `(K, 1)` with `K` a facet of
`B`, or `(B, 1 - e_j)`. -/
private theorem natCard_rank_facet_prod {B : Set V} (hB : PolytopeSet B) (hne : B.Nonempty)
    (h : ℕ) :
    Nat.card {p : Face B × (Fin h → Bool) //
        p.1.rank + cnt p.2 = finrank ℝ (vectorSpan ℝ B) + h} =
      Nat.card {K : Face B // K.rank = finrank ℝ (vectorSpan ℝ B)} + h := by
  have := hB.finite_face
  set d := finrank ℝ (vectorSpan ℝ B) with hd
  have hT : (Face.top hB.convex).rank = d + 1 := Face.rank_eq_finrank_vectorSpan_add_one _ hne
  have hf : ∀ K : Face B, K.rank = d → (K, fun _ : Fin h ↦ true).1.rank +
      cnt (K, fun _ : Fin h ↦ true).2 = d + h := fun K hK ↦ by
    simp [hK, (cnt_eq_h_iff _).2 rfl]
  have hg : ∀ j : Fin h, ((Face.top hB.convex), fun i : Fin h ↦ decide (i ≠ j)).1.rank +
      cnt ((Face.top hB.convex), fun i : Fin h ↦ decide (i ≠ j)).2 = d + h := fun j ↦ by
    have := cnt_single_not j
    simp only [hT]
    omega
  let f : {K : Face B // K.rank = d} ⊕ Fin h →
      {p : Face B × (Fin h → Bool) // p.1.rank + cnt p.2 = d + h} :=
    Sum.elim (fun K ↦ ⟨(K.val, fun _ ↦ true), hf K.val K.property⟩)
      fun j ↦ ⟨(Face.top hB.convex, fun i ↦ decide (i ≠ j)), hg j⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro (K | j) (K' | j') hKK
      · simp only [f, Sum.elim_inl, Subtype.mk.injEq, Prod.mk.injEq] at hKK
        exact congrArg Sum.inl (Subtype.ext hKK.1)
      · simp only [f, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq, Prod.mk.injEq] at hKK
        simpa using congrFun hKK.2 j'
      · simp only [f, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq, Prod.mk.injEq] at hKK
        simpa using congrFun hKK.2 j
      · simp only [f, Sum.elim_inr, Subtype.mk.injEq, Prod.mk.injEq] at hKK
        have := congrFun hKK.2 j'
        simp only [ne_eq, decide_not, not_true_eq_false, decide_false, Bool.not_eq_eq_eq_not,
          Bool.not_false, decide_eq_true_eq] at this
        rw [this]
    · rintro ⟨⟨K, ε⟩, hp⟩
      simp only at hp
      have hKle := Face.rank_le hB K
      have hcle := cnt_le ε
      by_cases h0 : cnt ε = h
      · refine ⟨Sum.inl ⟨K, by omega⟩, Subtype.ext (Prod.ext rfl ?_)⟩
        exact ((cnt_eq_h_iff ε).1 h0).symm
      · obtain ⟨j, rfl⟩ := exists_eq_single_not_of_cnt_add_one (by omega : cnt ε + 1 = h)
        have hK : K.rank = d + 1 := by omega
        refine ⟨Sum.inr j, Subtype.ext (Prod.ext ?_ rfl)⟩
        exact SetLike.coe_injective ((Face.coe_eq_iff_rank_eq hB hne K).2 hK).symm
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_sum]
  simp

/-- The pyramid `pyrModel h B` has `|V(B)| + h` vertices.
No nonemptiness is needed: for `B = ∅` the model is the hull of the `h` apices. -/
theorem ncard_extremePoints_pyrModel {B : Set V} (hB : PolytopeSet B) (h : ℕ) :
    (extremePoints ℝ (pyrModel h B)).ncard = (extremePoints ℝ B).ncard + h := by
  obtain ⟨e, he⟩ := pyrModel_orderIso hB h
  have hX := polytopeSet_pyrModel hB h
  rw [← hX.natCard_rank_eq_one, ← hB.natCard_rank_eq_one,
    natCard_rank_eq_of_orderIso e (fun G ↦ he G) 1]
  exact natCard_rank_one_prod hB h

/-- The pyramid `pyrModel h B` over a nonempty polytope `B` has `#facets(B) + h` facets; facets are
the faces of rank `dim`, as in `Face.rank`. -/
theorem natCard_facets_pyrModel {B : Set V} (hB : PolytopeSet B) (hne : B.Nonempty) (h : ℕ) :
    Nat.card {G : Face (pyrModel h B) // G.rank = finrank ℝ (vectorSpan ℝ (pyrModel h B))} =
      Nat.card {K : Face B // K.rank = finrank ℝ (vectorSpan ℝ B)} + h := by
  obtain ⟨e, he⟩ := pyrModel_orderIso hB h
  rw [finrank_vectorSpan_pyrModel hB hne h, natCard_rank_eq_of_orderIso e (fun G ↦ he G)]
  exact natCard_rank_facet_prod hB hne h

end Pyramid

/-! ### Simplices -/

section Simplex

/-- The standard `n`-simplex as an `Affine.Simplex`, with points the basis vectors `eᵢ`. -/
private noncomputable def stdSimplex' (n : ℕ) : Affine.Simplex ℝ (Fin (n + 1) → ℝ) n :=
  ⟨fun i ↦ Pi.single i 1, by
    convert (Pi.basisFun ℝ (Fin (n + 1))).linearIndependent.affineIndependent ℝ using 1
    ext i : 1
    exact (Pi.basisFun_apply ℝ (Fin (n + 1)) i).symm⟩

private theorem simplexModel_eq (n : ℕ) : simplexModel n = (stdSimplex' n).closedInterior := by
  rw [← Affine.Simplex.convexHull_eq_closedInterior]
  rfl

/-- The faces of the standard simplex are the subsets of its vertices: an order isomorphism with
`Finset (Fin (n + 1))`, `G ↦ {j | eⱼ ∈ G}`, which sends the rank to the cardinality. -/
private theorem exists_orderIso_simplexModel (n : ℕ) :
    ∃ e : Face (simplexModel n) ≃o Finset (Fin (n + 1)), ∀ G,
      G.rank = (e G).card ∧ ∀ j, j ∈ e G ↔ (Pi.single j 1 : Fin (n + 1) → ℝ) ∈ (G : Set _) := by
  obtain ⟨e, he, -⟩ := exists_orderIso_finset_closedInterior (stdSimplex' n)
  rw [simplexModel_eq]
  exact ⟨e, he⟩

/-- The vertices of a simplex are its points. -/
private theorem extremePoints_closedInterior {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (s : Affine.Simplex ℝ E n) : extremePoints ℝ s.closedInterior = range s.points := by
  obtain ⟨e, he, -⟩ := exists_orderIso_finset_closedInterior s
  have hP : PolytopeSet s.closedInterior := polytopeSet_closedInterior s
  ext v
  constructor
  · intro hv
    let G : Face s.closedInterior := ⟨{v}, convex_singleton _, isExtreme_singleton.2 hv⟩
    have h1 : G.rank = 1 := (Face.rank_eq_one_iff hP G).2 ⟨v, hv, rfl⟩
    obtain ⟨hr, hmem⟩ := he G
    rw [h1] at hr
    obtain ⟨j, hj⟩ := Finset.card_eq_one.1 hr.symm
    exact ⟨j, (hmem j).1 (hj ▸ Finset.mem_singleton_self j)⟩
  · rintro ⟨j, rfl⟩
    let G := e.symm {j}
    have hr : G.rank = 1 := by
      rw [(he G).1, e.apply_symm_apply]
      simp
    obtain ⟨w, hw, hGw⟩ := (Face.rank_eq_one_iff hP G).1 hr
    have hj : s.points j ∈ (G : Set E) := ((he G).2 j).1 (by simp [G])
    rw [hGw, mem_singleton_iff] at hj
    rwa [hj]

/-- The vertices of `Δ_p × Δ_q` are the products of vertices. -/
theorem extremePoints_simplexModel_prod (p q : ℕ) :
    extremePoints ℝ (simplexModel p ×ˢ simplexModel q) =
      Set.range fun ij : Fin (p + 1) × Fin (q + 1) ↦
        ((Pi.single ij.1 1 : Fin (p + 1) → ℝ), (Pi.single ij.2 1 : Fin (q + 1) → ℝ)) := by
  rw [extremePoints_prod, simplexModel_eq, simplexModel_eq, extremePoints_closedInterior,
    extremePoints_closedInterior]
  ext ⟨x, y⟩
  simp [stdSimplex', Prod.ext_iff]

private theorem finrank_vectorSpan_simplexModel (n : ℕ) :
    finrank ℝ (vectorSpan ℝ (simplexModel n)) = n := by
  have : vectorSpan ℝ (simplexModel n) = vectorSpan ℝ (range (stdSimplex' n).points) := by
    rw [← direction_affineSpan, ← direction_affineSpan, simplexModel_eq,
      ← Affine.Simplex.convexHull_eq_closedInterior, affineSpan_convexHull]
  rw [this]
  exact (stdSimplex' n).independent.finrank_vectorSpan (Fintype.card_fin _)

private theorem nonempty_simplexModel (n : ℕ) : (simplexModel n).Nonempty :=
  ⟨Pi.single 0 1, subset_convexHull ℝ _ ⟨0, rfl⟩⟩

/-- The dimension of `Δ_p × Δ_q` is `p + q`. -/
theorem finrank_vectorSpan_simplexModel_prod (p q : ℕ) :
    finrank ℝ (vectorSpan ℝ (simplexModel p ×ˢ simplexModel q)) = p + q := by
  have := (polytopeSet_simplexModel p).finiteDimensional_vectorSpan
  have := (polytopeSet_simplexModel q).finiteDimensional_vectorSpan
  rw [vectorSpan_prod_eq (nonempty_simplexModel p) (nonempty_simplexModel q),
    (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod, finrank_vectorSpan_simplexModel,
    finrank_vectorSpan_simplexModel]

end Simplex

/-! ### Facets of the product of two simplices -/

section Facets

variable {p q : ℕ}

/-- The face `K × L` of the product `Δ_p × Δ_q`. -/
private noncomputable def prodFace (K : Face (simplexModel p)) (L : Face (simplexModel q)) :
    Face (simplexModel p ×ˢ simplexModel q) :=
  ⟨(K : Set _) ×ˢ (L : Set _), K.isFaceOf.prod L.isFaceOf⟩

private theorem mem_prodFace {K : Face (simplexModel p)} {L : Face (simplexModel q)}
    {i : Fin (p + 1)} {j : Fin (q + 1)} :
    ((Pi.single i 1 : Fin (p + 1) → ℝ), (Pi.single j 1 : Fin (q + 1) → ℝ)) ∈
        ((prodFace K L : Face _) : Set _) ↔
      (Pi.single i 1 : Fin (p + 1) → ℝ) ∈ (K : Set (Fin (p + 1) → ℝ)) ∧
        (Pi.single j 1 : Fin (q + 1) → ℝ) ∈ (L : Set (Fin (q + 1) → ℝ)) :=
  Iff.rfl

/-- The sets `S ⊆ Fin (m + 1)` with `|S| = m` are the complements of a point. -/
private theorem exists_eq_erase {m : ℕ} {S : Finset (Fin (m + 1))} (hS : S.card = m) :
    ∃ j, S = Finset.univ.erase j := by
  obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
    by_contra! h
    have := Finset.card_eq_of_equiv_fintype (s := S) ⟨fun x ↦ x.val, fun x ↦ ⟨x, h x⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
    simp only [Fintype.card_fin] at this
    omega
  refine ⟨j, Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_⟩
  · exact Finset.mem_erase.2 ⟨fun h ↦ hj (h ▸ hx), Finset.mem_univ x⟩
  · rw [Finset.card_erase_of_mem (Finset.mem_univ j)]
    simp [hS]

/-- The facets of `Δ_p × Δ_q`, for `p, q ≥ 1`:
the `p + 1` faces `(Δ_p minus the vertex i) × Δ_q` and the `q + 1` faces
`Δ_p × (Δ_q minus the vertex j)`, and the vertex `(eᵢ, eⱼ)` misses exactly the facets `inl i` and
`inr j`. -/
theorem exists_facetEquiv_simplexModel_prod (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ e : Fin (p + 1) ⊕ Fin (q + 1) ≃
        {G : Face (simplexModel p ×ˢ simplexModel q) // G.rank = p + q},
      ∀ (i : Fin (p + 1)) (j : Fin (q + 1)) (k : Fin (p + 1) ⊕ Fin (q + 1)),
        ((Pi.single i 1 : Fin (p + 1) → ℝ), (Pi.single j 1 : Fin (q + 1) → ℝ)) ∉
          ((e k).val : Set _) ↔ k = Sum.inl i ∨ k = Sum.inr j := by
  classical
  obtain ⟨eP, hP⟩ := exists_orderIso_simplexModel p
  obtain ⟨eQ, hQ⟩ := exists_orderIso_simplexModel q
  have hPp := polytopeSet_simplexModel p
  have hQp := polytopeSet_simplexModel q
  have hnP : ∀ K : Face (simplexModel p), 0 < (eP K).card →
      (K : Set (Fin (p + 1) → ℝ)).Nonempty := fun K h ↦ by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    have := (Face.rank_eq_zero_iff K).2 h0
    rw [(hP K).1] at this
    omega
  have hnQ : ∀ L : Face (simplexModel q), 0 < (eQ L).card →
      (L : Set (Fin (q + 1) → ℝ)).Nonempty := fun L h ↦ by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    have := (Face.rank_eq_zero_iff L).2 h0
    rw [(hQ L).1] at this
    omega
  have hmP : ∀ (S : Finset (Fin (p + 1))) (i : Fin (p + 1)),
      (Pi.single i 1 : Fin (p + 1) → ℝ) ∈ ((eP.symm S : Face _) : Set _) ↔ i ∈ S := fun S i ↦ by
    rw [← (hP _).2 i, eP.apply_symm_apply]
  have hmQ : ∀ (S : Finset (Fin (q + 1))) (j : Fin (q + 1)),
      (Pi.single j 1 : Fin (q + 1) → ℝ) ∈ ((eQ.symm S : Face _) : Set _) ↔ j ∈ S := fun S j ↦ by
    rw [← (hQ _).2 j, eQ.apply_symm_apply]
  have hcP : ∀ S : Finset (Fin (p + 1)), (eP.symm S).rank = S.card := fun S ↦ by
    rw [(hP _).1, eP.apply_symm_apply]
  have hcQ : ∀ S : Finset (Fin (q + 1)), (eQ.symm S).rank = S.card := fun S ↦ by
    rw [(hQ _).1, eQ.apply_symm_apply]
  have hrank : ∀ (K : Face (simplexModel p)) (L : Face (simplexModel q)),
      (K : Set (Fin (p + 1) → ℝ)).Nonempty → (L : Set (Fin (q + 1) → ℝ)).Nonempty →
      (prodFace K L).rank + 1 = K.rank + L.rank :=
    fun K L hK hL ↦ Face.rank_prod_add_one hPp hQp K L hK hL
  let f : Fin (p + 1) ⊕ Fin (q + 1) → Face (simplexModel p ×ˢ simplexModel q) :=
    Sum.elim (fun i ↦ prodFace (eP.symm (Finset.univ.erase i)) (eQ.symm Finset.univ))
      fun j ↦ prodFace (eP.symm Finset.univ) (eQ.symm (Finset.univ.erase j))
  have hcard_erase_p : ∀ i : Fin (p + 1), (Finset.univ.erase i).card = p := fun i ↦ by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  have hcard_erase_q : ∀ j : Fin (q + 1), (Finset.univ.erase j).card = q := fun j ↦ by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j)]
    simp
  have hfr : ∀ k, (f k).rank = p + q := by
    rintro (i | j)
    · have := hrank (eP.symm (Finset.univ.erase i)) (eQ.symm Finset.univ)
        (hnP _ (by rw [eP.apply_symm_apply, hcard_erase_p]; omega))
        (hnQ _ (by rw [eQ.apply_symm_apply]; simp))
      rw [hcP, hcQ, hcard_erase_p] at this
      simp only [Finset.card_univ, Fintype.card_fin] at this
      change (prodFace _ _).rank = _
      omega
    · have := hrank (eP.symm Finset.univ) (eQ.symm (Finset.univ.erase j))
        (hnP _ (by rw [eP.apply_symm_apply]; simp))
        (hnQ _ (by rw [eQ.apply_symm_apply, hcard_erase_q]; omega))
      rw [hcP, hcQ, hcard_erase_q] at this
      simp only [Finset.card_univ, Fintype.card_fin] at this
      change (prodFace _ _).rank = _
      omega
  have hmem : ∀ (i : Fin (p + 1)) (j : Fin (q + 1)) (k : Fin (p + 1) ⊕ Fin (q + 1)),
      ((Pi.single i 1 : Fin (p + 1) → ℝ), (Pi.single j 1 : Fin (q + 1) → ℝ)) ∉
        ((f k : Face _) : Set _) ↔ k = Sum.inl i ∨ k = Sum.inr j := by
    rintro i j (i' | j')
    · simp only [f, Sum.elim_inl, mem_prodFace, hmP, hmQ]
      simp [eq_comm]
    · simp only [f, Sum.elim_inr, mem_prodFace, hmP, hmQ]
      simp [eq_comm]
  have hinj : Function.Injective f := by
    have : Nontrivial (Fin (p + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
    have : Nontrivial (Fin (q + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
    intro k k' hkk
    have h := fun i j ↦ by
      have := hmem i j k
      rw [hkk, hmem i j k'] at this
      exact this
    rcases k with a | a <;> rcases k' with b | b
    · have := (h a 0).2 (Or.inl rfl)
      simp only [Sum.inl.injEq, reduceCtorEq, or_false] at this
      rw [this]
    · obtain ⟨c, hc⟩ := exists_ne b
      have := (h a c).2 (Or.inl rfl)
      simp only [reduceCtorEq, Sum.inr.injEq, false_or] at this
      exact absurd this.symm hc
    · obtain ⟨c, hc⟩ := exists_ne b
      have := (h c a).2 (Or.inr rfl)
      simp only [Sum.inl.injEq, reduceCtorEq, or_false] at this
      exact absurd this.symm hc
    · have := (h 0 a).2 (Or.inr rfl)
      simp only [reduceCtorEq, Sum.inr.injEq, false_or] at this
      rw [this]
  have hsurj : Function.Surjective fun k ↦ (⟨f k, hfr k⟩ :
      {G : Face (simplexModel p ×ˢ simplexModel q) // G.rank = p + q}) := by
    rintro ⟨G, hG⟩
    have hGne : (G : Set ((Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ))).Nonempty := by
      by_contra h0
      rw [not_nonempty_iff_eq_empty] at h0
      have := (Face.rank_eq_zero_iff G).2 h0
      omega
    let K : Face (simplexModel p) := ⟨_, G.isFaceOf.fst_image⟩
    let L : Face (simplexModel q) := ⟨_, G.isFaceOf.snd_image⟩
    have hKne : (K : Set (Fin (p + 1) → ℝ)).Nonempty := hGne.image _
    have hLne : (L : Set (Fin (q + 1) → ℝ)).Nonempty := hGne.image _
    have hGeq : G = prodFace K L := SetLike.coe_injective G.isFaceOf.eq_prod
    have hr := hrank K L hKne hLne
    rw [← hGeq, hG, (hP K).1, (hQ L).1] at hr
    have h1 := Finset.card_le_univ (eP K)
    have h2 := Finset.card_le_univ (eQ L)
    simp only [Fintype.card_fin] at h1 h2
    by_cases hc : (eP K).card = p + 1
    · obtain ⟨j, hj⟩ := exists_eq_erase (S := eQ L) (by omega)
      have hKu : eP K = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hc)
      refine ⟨Sum.inr j, Subtype.ext ?_⟩
      change f (Sum.inr j) = G
      rw [hGeq]
      change prodFace _ _ = _
      rw [← hKu, ← hj, eP.symm_apply_apply, eQ.symm_apply_apply]
    · obtain ⟨i, hi⟩ := exists_eq_erase (S := eP K) (by omega)
      have hLu : eQ L = Finset.univ := Finset.eq_univ_of_card _ (by simp; omega)
      refine ⟨Sum.inl i, Subtype.ext ?_⟩
      change f (Sum.inl i) = G
      rw [hGeq]
      change prodFace _ _ = _
      rw [← hLu, ← hi, eP.symm_apply_apply, eQ.symm_apply_apply]
  exact ⟨Equiv.ofBijective _ ⟨fun k k' h ↦ hinj (congrArg Subtype.val h), hsurj⟩, hmem⟩

end Facets

/-! ### The models `pyr^h (Δ_p × Δ_q)` -/

section Models

/-- The dimension of `pyr^h (Δ_p × Δ_q)` is `p + q + h`. -/
theorem finrank_vectorSpan_pyrModel_simplexModel_prod (p q h : ℕ) :
    finrank ℝ (vectorSpan ℝ (pyrModel h (simplexModel p ×ˢ simplexModel q))) = p + q + h := by
  rw [finrank_vectorSpan_pyrModel ((polytopeSet_simplexModel p).prod (polytopeSet_simplexModel q))
    ((nonempty_simplexModel p).prod (nonempty_simplexModel q)) h,
    finrank_vectorSpan_simplexModel_prod]

/-- `pyr^h (Δ_p × Δ_q)` has `(p + 1) (q + 1) + h` vertices. -/
theorem ncard_extremePoints_pyrModel_simplexModel_prod (p q h : ℕ) :
    (extremePoints ℝ (pyrModel h (simplexModel p ×ˢ simplexModel q))).ncard =
      (p + 1) * (q + 1) + h := by
  rw [ncard_extremePoints_pyrModel ((polytopeSet_simplexModel p).prod (polytopeSet_simplexModel q)),
    extremePoints_simplexModel_prod, ← Set.image_univ, Set.ncard_image_of_injective _ ?_]
  · simp [Set.ncard_univ]
  · rintro ⟨i, j⟩ ⟨i', j'⟩ hij
    simp only [Prod.mk.injEq, Pi.single_left_inj (one_ne_zero : (1 : ℝ) ≠ 0)] at hij
    rw [hij.1, hij.2]

/-- `pyr^h (Δ_p × Δ_q)` has `p + q + h + 2` facets for `p, q ≥ 1`: `p + q + 2` facets of `Δ_p × Δ_q`
and one more for each apex. -/
theorem natCard_facets_pyrModel_simplexModel_prod {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (h : ℕ) :
    Nat.card {G : Face (pyrModel h (simplexModel p ×ˢ simplexModel q)) // G.rank = p + q + h} =
      p + q + h + 2 := by
  have h1 := natCard_facets_pyrModel ((polytopeSet_simplexModel p).prod
    (polytopeSet_simplexModel q))
    ((nonempty_simplexModel p).prod (nonempty_simplexModel q)) h
  rw [finrank_vectorSpan_pyrModel_simplexModel_prod, finrank_vectorSpan_simplexModel_prod] at h1
  obtain ⟨e, -⟩ := exists_facetEquiv_simplexModel_prod hp hq
  rw [h1, ← Nat.card_congr e, Nat.card_sum]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

end Models

/-! ### Transfers of combinatorial type -/

section Transfer

variable {V E F : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

/-- `pyrModel 0 B` has the type of `B`. -/
theorem combEquiv_pyrModel_zero {B : Set V} (hB : PolytopeSet B) : CombEquiv (pyrModel 0 B) B := by
  obtain ⟨e, -⟩ := pyrModel_orderIso hB 0
  exact ⟨e.trans ⟨Equiv.prodUnique _ _, by simp [Prod.le_def]⟩⟩

/-- Iterated pyramids over combinatorially equivalent polytopes are combinatorially equivalent. -/
theorem CombEquiv.pyrModel {B : Set V} {B' : Set F} (hB : PolytopeSet B) (hB' : PolytopeSet B')
    (hBB' : CombEquiv B B') (h : ℕ) : CombEquiv (pyrModel h B) (pyrModel h B') := by
  obtain ⟨e, -⟩ := pyrModel_orderIso hB h
  obtain ⟨e', -⟩ := pyrModel_orderIso hB' h
  obtain ⟨f⟩ := hBB'
  exact ⟨(e.trans (orderIsoProdCongr f (OrderIso.refl _))).trans e'.symm⟩

/-- A product is combinatorially equivalent to the swapped product: `Prod.swap` is an affine
isomorphism. -/
theorem combEquiv_prod_comm (A : Set E) (B : Set F) : CombEquiv (A ×ˢ B) (B ×ˢ A) := by
  have := combEquiv_image_of_injective (LinearEquiv.prodComm ℝ E F).toLinearMap.toAffineMap
    (LinearEquiv.prodComm ℝ E F).injective (A ×ˢ B)
  rwa [show (LinearEquiv.prodComm ℝ E F).toLinearMap.toAffineMap '' (A ×ˢ B) = B ×ˢ A from
    Set.image_swap_prod A B] at this

end Transfer

end KalaiD5
