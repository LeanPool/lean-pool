/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.RidgeMoments
public import LeanPool.KalaiD5.Geometry.Edge
public import LeanPool.KalaiD5.LocalGeometry.PackingEquality
public import LeanPool.KalaiD5.LocalGeometry.ProductTypeFaces

/-!
# Faces of a triangular prism, and facets of negative moment

Write `Pr = simplexModel 2 ×ˢ simplexModel 1` (shorthand of this text only) and `f₀ C` for
`(extremePoints ℝ (C : Set E)).ncard`. Only the face poset is used: a prism is a polytope `K` with
`CombEquiv K Pr`, read through the pair description `exists_pairIso_of_combEquiv`.
* `CombEquiv.prism_faces` (a): the face numbers `(6, 9, 5)`, the three squares, `Δ₂ = 3`. The
  counts `6` and `5` are `PolytopeSet.prismModel_counts` transported along `hP`; the rest
  are finite facts about `WithBot (PairFace 2 1)`, proved by kernel `decide`.
* `CombEquiv.exists_prism_labelling` (b): the vertex `ι (i, j)` is the vertex whose face is the
  pair `({i}, {j})`; the edges and the squares are read off the pairs.
* `CombEquiv.prism_inter_squares`, `prism_extremePoints_eq_union_squares`,
  `prism_existsUnique_neighbour`, `prism_opposite`, `prism_level` (c): two squares of a prism.
* `PolytopeSet.ncard_extremePoints_le_natCard_facets_add_one` and
  `PolytopeSet.combEquiv_prism_of_natCard_facets_lt`: a three-polytope with
  at most six vertices has at most one more vertex than facets, and fewer facets than vertices force
  the type of the prism, by the ridge moment and `PolytopeSet.combEquiv_prism_of_counts`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E}

/-! ### The prism on the pairs, and the finite facts -/

/-- The vertex `({i}, {j})` of the model `Δ_2 × Δ_1`, as an element of `WithBot (PairFace 2 1)`. -/
private def atomB (a : Fin 3 × Fin 2) : WithBot (PairFace 2 1) :=
  ((⟨{a.1}, Finset.singleton_nonempty _⟩, ⟨{a.2}, Finset.singleton_nonempty _⟩) : PairFace 2 1)

/-- The vertices `(i, j)` and `(i', j')` of the prism span an edge: exactly one coordinate
differs. -/
private def PrismAdj (a b : Fin 3 × Fin 2) : Prop :=
  (a.1 = b.1 ∧ a.2 ≠ b.2) ∨ (a.1 ≠ b.1 ∧ a.2 = b.2)

private instance (a b : Fin 3 × Fin 2) : Decidable (PrismAdj a b) :=
  inferInstanceAs (Decidable ((a.1 = b.1 ∧ a.2 ≠ b.2) ∨ (a.1 ≠ b.1 ∧ a.2 = b.2)))

section Finite

private instance (a : Fin 3 × Fin 2) (z : WithBot (PairFace 2 1)) :
    Decidable (atomB a ≤ z) :=
  inferInstanceAs (Decidable (atomB a ≤ z))

private theorem prism_top : ∀ z : WithBot (PairFace 2 1), (∀ w, w ≤ z) → rkB z = 4 := by decide

private theorem prism_card_rank_two :
    (Finset.univ.filter fun z : WithBot (PairFace 2 1) ↦ rkB z = 2).card = 9 := by decide

private theorem prism_vertices_rank_three :
    ∀ z : WithBot (PairFace 2 1), rkB z = 3 → f0B z = 3 ∨ f0B z = 4 := by decide

private theorem prism_card_squares :
    (Finset.univ.filter fun z : WithBot (PairFace 2 1) ↦ rkB z = 3 ∧ f0B z = 4).card = 3 := by
  decide

private theorem prism_rkB_atomB : ∀ a, rkB (atomB a) = 1 := by decide

private theorem prism_atomB_injective : ∀ a b, atomB a = atomB b → a = b := by decide

private theorem prism_exists_atomB : ∀ z : WithBot (PairFace 2 1), rkB z = 1 → ∃ a, atomB a = z
    := by
  decide

private theorem prism_adj_of_rank_two :
    ∀ (a b : Fin 3 × Fin 2) (z : WithBot (PairFace 2 1)), atomB a ≤ z → atomB b ≤ z → rkB z = 2 →
      a ≠ b → PrismAdj a b := by decide

private theorem prism_exists_rank_two : ∀ a b : Fin 3 × Fin 2, PrismAdj a b →
    a ≠ b ∧ ∃ z : WithBot (PairFace 2 1), rkB z = 2 ∧ atomB a ≤ z ∧ atomB b ≤ z := by decide

private theorem prism_squares_iff : ∀ z : WithBot (PairFace 2 1), rkB z = 3 →
    (f0B z = 4 ↔ ∃ i i' : Fin 3, i ≠ i' ∧
      ∀ a : Fin 3 × Fin 2, atomB a ≤ z ↔ (a.1 = i ∨ a.1 = i')) := by decide

/-- The pair `z` is a square: a face of rank `3` with `4` vertices. -/
private def IsSquareB (z : WithBot (PairFace 2 1)) : Prop := rkB z = 3 ∧ f0B z = 4

private instance (z : WithBot (PairFace 2 1)) : Decidable (IsSquareB z) :=
  inferInstanceAs (Decidable (rkB z = 3 ∧ f0B z = 4))

private theorem prism_inter : ∀ z z' : WithBot (PairFace 2 1), IsSquareB z → IsSquareB z' →
    z ≠ z' → ∀ w : WithBot (PairFace 2 1),
      (∀ a, atomB a ≤ w ↔ atomB a ≤ z ∧ atomB a ≤ z') → rkB w = 2 := by decide

private theorem prism_union : ∀ z z' : WithBot (PairFace 2 1), IsSquareB z → IsSquareB z' →
    z ≠ z' → ∀ a, atomB a ≤ z ∨ atomB a ≤ z' := by decide

private abbrev PrismLabel := Fin 3 × Fin 2
private abbrev PrismFace := WithBot (PairFace 2 1)

private def differentSquares (z z' : PrismFace) : Prop := IsSquareB z ∧ IsSquareB z' ∧ z ≠ z'

private instance (z z' : PrismFace) : Decidable (differentSquares z z') := by
  unfold differentSquares
  infer_instance

private def neighbourRule (z z' : PrismFace) : Prop :=
  ∀ b : PrismLabel, ¬ (atomB b ≤ z ∧ atomB b ≤ z') →
    ∃ c : PrismLabel, (atomB c ≤ z ∧ atomB c ≤ z') ∧ PrismAdj b c ∧
      ∀ c' : PrismLabel, (atomB c' ≤ z ∧ atomB c' ≤ z') → PrismAdj b c' → c' = c

private instance (z z' : PrismFace) : Decidable (neighbourRule z z') := by
  unfold neighbourRule
  infer_instance

private theorem prism_neighbour :
    ∀ z z' : PrismFace, IsSquareB z → IsSquareB z' → z ≠ z' → neighbourRule z z' := by
  have checked : ∀ z z' : PrismFace, differentSquares z z' → neighbourRule z z' := by decide
  exact fun z z' hz hz' hne ↦ checked z z' ⟨hz, hz', hne⟩

private def oppositeRule (z z' : PrismFace) : Prop :=
  ∀ b b' : PrismLabel, atomB b ≤ z → atomB b' ≤ z → ¬ atomB b ≤ z' → ¬ atomB b' ≤ z' →
    b ≠ b' → PrismAdj b b' ∧
      ∀ c : PrismLabel, atomB c ≤ z → atomB c ≤ z' → ¬ (PrismAdj b c ∧ PrismAdj b' c)

private instance (z z' : PrismFace) : Decidable (oppositeRule z z') := by
  unfold oppositeRule
  infer_instance

private theorem prism_opposite_aux :
    ∀ z z' : PrismFace, IsSquareB z → IsSquareB z' → z ≠ z' → oppositeRule z z' := by
  have checked : ∀ z z' : PrismFace, differentSquares z z' → oppositeRule z z' := by decide
  exact fun z z' hz hz' hne ↦ checked z z' ⟨hz, hz', hne⟩

private def levelRule (z z' : PrismFace) : Prop :=
  ∀ b b' : PrismLabel, atomB b ≤ z → atomB b' ≤ z' → ¬ atomB b ≤ z' → ¬ atomB b' ≤ z →
    (PrismAdj b b' ↔ ∃ c : PrismLabel, atomB c ≤ z ∧ atomB c ≤ z' ∧ PrismAdj b c ∧ PrismAdj b' c)

private instance (z z' : PrismFace) : Decidable (levelRule z z') := by
  unfold levelRule
  infer_instance

private theorem prism_level_aux :
    ∀ z z' : PrismFace, IsSquareB z → IsSquareB z' → z ≠ z' → levelRule z z' := by
  have checked : ∀ z z' : PrismFace, differentSquares z z' → levelRule z z' := by decide
  exact fun z z' hz hz' hne ↦ checked z z' ⟨hz, hz', hne⟩

end Finite

/-! ### Vertices and edges -/

private theorem mem_extremePoints_face {C : Face K} {w : E} :
    w ∈ extremePoints ℝ (C : Set E) ↔ w ∈ (C : Set E) ∧ w ∈ extremePoints ℝ K := by
  have := C.isFaceOf.extremePoints_eq
  change w ∈ extremePoints ℝ C.carrier ↔ _
  rw [this]
  rfl

private theorem mem_extremePoints_inter {Q Q' : Face K} {w : E} :
    w ∈ extremePoints ℝ ((Q : Set E) ∩ Q') ↔
      (w ∈ (Q : Set E) ∧ w ∈ (Q' : Set E)) ∧ w ∈ extremePoints ℝ K :=
  mem_extremePoints_face (C := ⟨(Q : Set E) ∩ Q', Q.isFaceOf.inter Q'.isFaceOf⟩)

/-- A face of rank `2` containing two distinct vertices is the segment between them. -/
private theorem coe_eq_segment_of_rank_two (hK : PolytopeSet K) {G : Face K} (hG : G.rank = 2)
    {x y : E} (hx : x ∈ extremePoints ℝ K) (hy : y ∈ extremePoints ℝ K) (hxG : x ∈ (G : Set E))
    (hyG : y ∈ (G : Set E)) (hxy : x ≠ y) : (G : Set E) = segment ℝ x y := by
  obtain ⟨v, -, w, -, -, hGvw⟩ := (Face.rank_eq_two_iff hK G).1 hG
  have hext : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ K :=
    G.isFaceOf.extremePoints_eq
  have hV : extremePoints ℝ (G : Set E) = {v, w} := by rw [hGvw, extremePoints_segment]
  have hxV : x ∈ extremePoints ℝ (G : Set E) := hext ▸ ⟨hxG, hx⟩
  have hyV : y ∈ extremePoints ℝ (G : Set E) := hext ▸ ⟨hyG, hy⟩
  rw [hV] at hxV hyV
  rw [hGvw]
  rcases hxV with rfl | hxw <;> rcases hyV with rfl | hyw
  · exact absurd rfl hxy
  · rw [mem_singleton_iff.1 hyw]
  · rw [mem_singleton_iff.1 hxw, segment_symm]
  · exact absurd ((mem_singleton_iff.1 hxw).trans (mem_singleton_iff.1 hyw).symm) hxy

/-! ### The labelling -/

/-- The labelling of the vertices of a prism: with `Θ` the pair description, `ι (i, j)` is the
vertex
of the face `({i}, {j})`. It is injective with range `V(K)`, a vertex lies in a face iff its pair
lies
below the pair of the face, and two vertices span an edge iff exactly one coordinate differs. -/
private theorem exists_labelling (hK : PolytopeSet K)
    (hP : CombEquiv K (simplexModel 2 ×ˢ simplexModel 1)) :
    ∃ Θ : Face K ≃o WithBot (PairFace 2 1), IsPairIso Θ ∧
      ∃ ι : Fin 3 × Fin 2 → E, Function.Injective ι ∧ Set.range ι = extremePoints ℝ K ∧
        (∀ a (C : Face K), ι a ∈ (C : Set E) ↔ atomB a ≤ Θ C) ∧
        ∀ a b, IsEdge K (ι a) (ι b) ↔ PrismAdj a b := by
  obtain ⟨Θ, h⟩ := exists_pairIso_of_combEquiv hK hP
  refine ⟨Θ, h, ?_⟩
  have hrk : ∀ a, (Θ.symm (atomB a)).rank = 1 := fun a ↦ by
    rw [rank_eq_rkB h, Θ.apply_symm_apply]
    exact prism_rkB_atomB a
  choose ι hιK hι using fun a ↦ (Face.rank_eq_one_iff hK _).1 (hrk a)
  have hmem : ∀ a (C : Face K), ι a ∈ (C : Set E) ↔ atomB a ≤ Θ C := fun a C ↦ by
    rw [← Θ.symm_apply_le]
    change _ ↔ (Θ.symm (atomB a) : Set E) ⊆ C
    rw [hι a, singleton_subset_iff]
  have hinj : Function.Injective ι := fun a b hab ↦
    prism_atomB_injective a b
      (Θ.symm.injective (SetLike.coe_injective (by rw [hι a, hι b, hab])))
  have hrange : Set.range ι = extremePoints ℝ K := by
    refine Subset.antisymm (by rintro _ ⟨a, rfl⟩; exact hιK a) fun v hv ↦ ?_
    let V : Face K := ⟨{v}, convex_singleton _, isExtreme_singleton.2 hv⟩
    have hV : V.rank = 1 := (Face.rank_eq_one_iff hK V).2 ⟨v, hv, rfl⟩
    obtain ⟨a, ha⟩ := prism_exists_atomB (Θ V) (by rw [← rank_eq_rkB h]; exact hV)
    exact ⟨a, mem_singleton_iff.1 ((hmem a V).2 ha.le)⟩
  refine ⟨ι, hinj, hrange, hmem, fun a b ↦ ⟨fun ⟨G, hG2, hGseg⟩ ↦ ?_, fun hadj ↦ ?_⟩⟩
  · have hne := (G.rank_eq_two_iff_of_coe_eq_segment hGseg).1 hG2
    have ha : ι a ∈ (G : Set E) := hGseg ▸ left_mem_segment ℝ _ _
    have hb : ι b ∈ (G : Set E) := hGseg ▸ right_mem_segment ℝ _ _
    exact prism_adj_of_rank_two a b (Θ G) ((hmem a G).1 ha) ((hmem b G).1 hb)
      (by rw [← rank_eq_rkB h]; exact hG2) fun hab ↦ hne (congrArg ι hab)
  · obtain ⟨hab, z, hz, h1, h2⟩ := prism_exists_rank_two a b hadj
    have hG2 : (Θ.symm z).rank = 2 := by
      rw [rank_eq_rkB h, Θ.apply_symm_apply]
      exact hz
    refine ⟨Θ.symm z, hG2, coe_eq_segment_of_rank_two hK hG2 (hrange.subset (mem_range_self a))
      (hrange.subset (mem_range_self b)) ((hmem a _).2 (by rwa [Θ.apply_symm_apply]))
      ((hmem b _).2 (by rwa [Θ.apply_symm_apply])) fun hιab ↦ hab (hinj hιab)⟩

/-- The vertices of a face `C` are the `ι a` whose pair lies below the pair of `C`. -/
private theorem extremePoints_face_eq_image {Θ : Face K ≃o WithBot (PairFace 2 1)}
    {ι : Fin 3 × Fin 2 → E} (hrange : Set.range ι = extremePoints ℝ K)
    (hmem : ∀ a (C : Face K), ι a ∈ (C : Set E) ↔ atomB a ≤ Θ C) (C : Face K) :
    extremePoints ℝ (C : Set E) = ι '' {a | atomB a ≤ Θ C} := by
  ext w
  rw [mem_extremePoints_face]
  constructor
  · rintro ⟨hwC, hwK⟩
    obtain ⟨a, rfl⟩ := hrange.symm.subset hwK
    exact ⟨a, (hmem a C).1 hwC, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(hmem a C).2 ha, hrange.subset (mem_range_self a)⟩

/-! ### Faces of a triangular prism -/

/-- Part (a): a polytope `K` of type `Δ₂ × Δ₁` has dimension `3` and `6` vertices;
its numbers of faces of ranks `2` and `3` are `9` and `5`; every face of rank `3` has `3` or `4`
vertices, exactly three have `4` (the squares), and `Δ₂(K) = 3`. -/
theorem CombEquiv.prism_faces (hK : PolytopeSet K)
    (hP : CombEquiv K (simplexModel 2 ×ˢ simplexModel 1)) :
    finrank ℝ (vectorSpan ℝ K) = 3 ∧ (extremePoints ℝ K).ncard = 6 ∧
      Nat.card {G : Face K // G.rank = 2} = 9 ∧ Nat.card {G : Face K // G.rank = 3} = 5 ∧
      (∀ C : Face K, C.rank = 3 →
        (extremePoints ℝ (C : Set E)).ncard = 3 ∨ (extremePoints ℝ (C : Set E)).ncard = 4) ∧
      Nat.card {C : Face K // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4} = 3 ∧
      twoFaceExcess K = 3 := by
  obtain ⟨Θ, h⟩ := exists_pairIso_of_combEquiv hK hP
  have hPr : PolytopeSet (simplexModel 2 ×ˢ simplexModel 1) :=
    (polytopeSet_simplexModel 2).prod (polytopeSet_simplexModel 1)
  have hcounts := PolytopeSet.prismModel_counts
  have hv : (extremePoints ℝ K).ncard = 6 := by
    rw [← hK.natCard_rank_eq_one, hP.natCard_rank_eq hK hPr 1, hPr.natCard_rank_eq_one]
    exact hcounts.1
  have hf3 : Nat.card {G : Face K // G.rank = 3} = 5 :=
    (hP.natCard_rank_eq hK hPr 3).trans hcounts.2
  have htop : (⟨K, IsFaceOf.self hK.convex⟩ : Face K).rank = 4 := by
    rw [rank_eq_rkB h]
    refine prism_top _ fun w ↦ ?_
    have : Θ.symm w ≤ (⟨K, IsFaceOf.self hK.convex⟩ : Face K) :=
      (Θ.symm w).isFaceOf.isExtreme.subset
    simpa using Θ.monotone this
  have hne : K.Nonempty := by
    by_contra hemp
    have := (Face.rank_eq_zero_iff (⟨K, IsFaceOf.self hK.convex⟩ : Face K)).2
      (not_nonempty_iff_eq_empty.1 hemp)
    omega
  have hd : finrank ℝ (vectorSpan ℝ K) = 3 := by
    rw [Face.rank_eq_finrank_vectorSpan_add_one _ hne] at htop
    change finrank ℝ (vectorSpan ℝ K) + 1 = 4 at htop
    omega
  refine ⟨hd, hv, (natCard_face_eq hK h (fun _ a _ ↦ a = 2)).trans prism_card_rank_two, hf3,
    fun C hC ↦ ?_, (natCard_face_eq hK h (fun _ a b ↦ a = 3 ∧ b = 4)).trans prism_card_squares, ?_⟩
  · rw [ncard_extremePoints_eq_f0B hK h]
    rw [rank_eq_rkB h] at hC
    exact prism_vertices_rank_three _ hC
  · rw [hK.twoFaceExcess_eq_of_finrank_eq_three hd, hv, hf3]
    norm_num

/-- Part (b): a labelling `ι : {0, 1, 2} × {0, 1} → V(K)` of the vertices of a prism,
two vertices spanning an edge iff exactly one coordinate differs; a face of rank `3` has `4`
vertices iff its vertices are `ι ({i, i'} × {0, 1})` for some `i ≠ i'`. -/
theorem CombEquiv.exists_prism_labelling (hK : PolytopeSet K)
    (hP : CombEquiv K (simplexModel 2 ×ˢ simplexModel 1)) :
    ∃ ι : Fin 3 × Fin 2 → E, Function.Injective ι ∧ Set.range ι = extremePoints ℝ K ∧
      (∀ a b, IsEdge K (ι a) (ι b) ↔ (a.1 = b.1 ∧ a.2 ≠ b.2) ∨ (a.1 ≠ b.1 ∧ a.2 = b.2)) ∧
      ∀ C : Face K, C.rank = 3 →
        ((extremePoints ℝ (C : Set E)).ncard = 4 ↔ ∃ i i' : Fin 3, i ≠ i' ∧
          extremePoints ℝ (C : Set E) = ι '' {a | a.1 = i ∨ a.1 = i'}) := by
  obtain ⟨Θ, h, ι, hinj, hrange, hmem, hadj⟩ := exists_labelling hK hP
  refine ⟨ι, hinj, hrange, hadj, fun C hC ↦ ?_⟩
  rw [rank_eq_rkB h] at hC
  rw [ncard_extremePoints_eq_f0B hK h, prism_squares_iff _ hC,
    extremePoints_face_eq_image hrange hmem C]
  constructor
  · rintro ⟨i, i', hii, hS⟩
    exact ⟨i, i', hii, congrArg (ι '' ·) (Set.ext hS)⟩
  · rintro ⟨i, i', hii, hS⟩
    exact ⟨i, i', hii, fun a ↦ Set.ext_iff.1 (hinj.image_injective hS) a⟩

/-! ### Two squares of a prism -/

/-- The data of two distinct squares `Q, Q'` of a prism: the labelling `ι`, the pairs `s, s'` of
`Q, Q'`, which are distinct squares, and the intersection `Q ∩ Q'`, a face, has rank `2`. -/
private theorem exists_square_data (hK : PolytopeSet K)
    (hP : CombEquiv K (simplexModel 2 ×ˢ simplexModel 1)) {Q Q' : Face K} (hQ : Q.rank = 3)
    (hQ4 : (extremePoints ℝ (Q : Set E)).ncard = 4) (hQ' : Q'.rank = 3)
    (hQ'4 : (extremePoints ℝ (Q' : Set E)).ncard = 4) (hne : Q ≠ Q') :
    ∃ (ι : Fin 3 × Fin 2 → E) (s s' : WithBot (PairFace 2 1)), Function.Injective ι ∧
      Set.range ι = extremePoints ℝ K ∧ (∀ b c, IsEdge K (ι b) (ι c) ↔ PrismAdj b c) ∧
      IsSquareB s ∧ IsSquareB s' ∧ s ≠ s' ∧ (∀ a, ι a ∈ (Q : Set E) ↔ atomB a ≤ s) ∧
      (∀ a, ι a ∈ (Q' : Set E) ↔ atomB a ≤ s') ∧
      ∀ L : Face K, (L : Set E) = (Q : Set E) ∩ Q' → L.rank = 2 := by
  obtain ⟨Θ, h, ι, hinj, hrange, hmem, hadj⟩ := exists_labelling hK hP
  have hs : IsSquareB (Θ Q) :=
    ⟨by rw [← rank_eq_rkB h]; exact hQ, by rw [← ncard_extremePoints_eq_f0B hK h]; exact hQ4⟩
  have hs' : IsSquareB (Θ Q') :=
    ⟨by rw [← rank_eq_rkB h]; exact hQ', by rw [← ncard_extremePoints_eq_f0B hK h]; exact hQ'4⟩
  have hss : Θ Q ≠ Θ Q' := fun he ↦ hne (Θ.injective he)
  refine ⟨ι, Θ Q, Θ Q', hinj, hrange, hadj, hs, hs', hss, fun a ↦ hmem a Q, fun a ↦ hmem a Q',
    fun L hL ↦ ?_⟩
  rw [rank_eq_rkB h]
  refine prism_inter _ _ hs hs' hss _ fun a ↦ ?_
  rw [← hmem a L, ← hmem a Q, ← hmem a Q', hL]
  exact Iff.rfl

variable {Q Q' : Face K}

/-- Part (c): two distinct squares of a prism meet in an edge. -/
theorem CombEquiv.prism_inter_squares (hK : PolytopeSet K)
    (hP : CombEquiv K (simplexModel 2 ×ˢ simplexModel 1)) (hQ : Q.rank = 3)
    (hQ4 : (extremePoints ℝ (Q : Set E)).ncard = 4) (hQ' : Q'.rank = 3)
    (hQ'4 : (extremePoints ℝ (Q' : Set E)).ncard = 4) (hne : Q ≠ Q') :
    ∃ L : Face K, L.rank = 2 ∧ (L : Set E) = (Q : Set E) ∩ Q' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hL⟩ := exists_square_data hK hP hQ hQ4 hQ' hQ'4 hne
  exact ⟨⟨(Q : Set E) ∩ Q', Q.isFaceOf.inter Q'.isFaceOf⟩, hL _ rfl, rfl⟩

/-- Part (c): the vertices of a prism are those of two distinct squares. -/
theorem CombEquiv.prism_extremePoints_eq_union_squares (hK : PolytopeSet K)
    (hP : CombEquiv K (simplexModel 2 ×ˢ simplexModel 1)) (hQ : Q.rank = 3)
    (hQ4 : (extremePoints ℝ (Q : Set E)).ncard = 4) (hQ' : Q'.rank = 3)
    (hQ'4 : (extremePoints ℝ (Q' : Set E)).ncard = 4) (hne : Q ≠ Q') :
    extremePoints ℝ K = extremePoints ℝ (Q : Set E) ∪ extremePoints ℝ (Q' : Set E) := by
  obtain ⟨ι, s, s', -, hrange, -, hs, hs', hss, hmQ, hmQ', -⟩ :=
    exists_square_data hK hP hQ hQ4 hQ' hQ'4 hne
  refine Subset.antisymm (fun w hw ↦ ?_) (union_subset (fun w hw ↦ (mem_extremePoints_face.1 hw).2)
    fun w hw ↦ (mem_extremePoints_face.1 hw).2)
  obtain ⟨a, rfl⟩ := hrange.symm.subset hw
  rcases prism_union s s' hs hs' hss a with h | h
  · exact Or.inl (mem_extremePoints_face.2 ⟨(hmQ a).2 h, hw⟩)
  · exact Or.inr (mem_extremePoints_face.2 ⟨(hmQ' a).2 h, hw⟩)

/-- Part (c): a vertex of a prism off the edge `Q ∩ Q'` of two squares has exactly one
neighbour on that edge. -/
theorem CombEquiv.prism_existsUnique_neighbour {z : E} (hK : PolytopeSet K)
    (hP : CombEquiv K (simplexModel 2 ×ˢ simplexModel 1)) (hQ : Q.rank = 3)
    (hQ4 : (extremePoints ℝ (Q : Set E)).ncard = 4) (hQ' : Q'.rank = 3)
    (hQ'4 : (extremePoints ℝ (Q' : Set E)).ncard = 4) (hne : Q ≠ Q')
    (hz : z ∈ extremePoints ℝ K) (hzL : z ∉ (Q : Set E) ∩ Q') :
    ∃! a, a ∈ extremePoints ℝ ((Q : Set E) ∩ Q') ∧ IsEdge K z a := by
  obtain ⟨ι, s, s', -, hrange, hadj, hs, hs', hss, hmQ, hmQ', -⟩ :=
    exists_square_data hK hP hQ hQ4 hQ' hQ'4 hne
  obtain ⟨b, rfl⟩ := hrange.symm.subset hz
  obtain ⟨c, ⟨hc, hc'⟩, hbc, huniq⟩ := prism_neighbour s s' hs hs' hss b fun ⟨h1, h2⟩ ↦
    hzL ⟨(hmQ b).2 h1, (hmQ' b).2 h2⟩
  refine ⟨ι c, ⟨mem_extremePoints_inter.2 ⟨⟨(hmQ c).2 hc, (hmQ' c).2 hc'⟩,
    hrange.subset (mem_range_self c)⟩, (hadj b c).2 hbc⟩, ?_⟩
  rintro a ⟨ha, hE⟩
  obtain ⟨⟨h1, h2⟩, haK⟩ := mem_extremePoints_inter.1 ha
  obtain ⟨c', rfl⟩ := hrange.symm.subset haK
  rw [huniq c' ⟨(hmQ c').1 h1, (hmQ' c').1 h2⟩ ((hadj b c').1 hE)]

/-- Part (c): the two vertices of a square off a neighbouring square are adjacent, and
have no common neighbour on the common edge. -/
theorem CombEquiv.prism_opposite {z z' : E} (hK : PolytopeSet K)
    (hP : CombEquiv K (simplexModel 2 ×ˢ simplexModel 1)) (hQ : Q.rank = 3)
    (hQ4 : (extremePoints ℝ (Q : Set E)).ncard = 4) (hQ' : Q'.rank = 3)
    (hQ'4 : (extremePoints ℝ (Q' : Set E)).ncard = 4) (hne : Q ≠ Q')
    (hz : z ∈ extremePoints ℝ (Q : Set E)) (hz' : z' ∈ extremePoints ℝ (Q : Set E))
    (hzQ' : z ∉ (Q' : Set E)) (hz'Q' : z' ∉ (Q' : Set E)) (hzz' : z ≠ z') :
    IsEdge K z z' ∧ ∀ a ∈ (Q : Set E) ∩ Q', ¬ (IsEdge K z a ∧ IsEdge K z' a) := by
  obtain ⟨ι, s, s', -, hrange, hadj, hs, hs', hss, hmQ, hmQ', -⟩ :=
    exists_square_data hK hP hQ hQ4 hQ' hQ'4 hne
  obtain ⟨hzQ, hzK⟩ := mem_extremePoints_face.1 hz
  obtain ⟨hz'Q, hz'K⟩ := mem_extremePoints_face.1 hz'
  obtain ⟨b, rfl⟩ := hrange.symm.subset hzK
  obtain ⟨b', rfl⟩ := hrange.symm.subset hz'K
  obtain ⟨h1, h2⟩ := prism_opposite_aux s s' hs hs' hss b b' ((hmQ b).1 hzQ) ((hmQ b').1 hz'Q)
    (fun h ↦ hzQ' ((hmQ' b).2 h)) (fun h ↦ hz'Q' ((hmQ' b').2 h)) fun e ↦ hzz' (congrArg ι e)
  refine ⟨(hadj b b').2 h1, fun a ha ⟨e1, e2⟩ ↦ ?_⟩
  obtain ⟨c, rfl⟩ := hrange.symm.subset e1.mem_extremePoints_right
  exact h2 c ((hmQ c).1 ha.1) ((hmQ' c).1 ha.2) ⟨(hadj b c).1 e1, (hadj b' c).1 e2⟩

/-- Part (c): a vertex of `Q` off `Q'` and a vertex of `Q'` off `Q` are adjacent iff they
have a common neighbour on the edge `Q ∩ Q'`. -/
theorem CombEquiv.prism_level {z z' : E} (hK : PolytopeSet K)
    (hP : CombEquiv K (simplexModel 2 ×ˢ simplexModel 1)) (hQ : Q.rank = 3)
    (hQ4 : (extremePoints ℝ (Q : Set E)).ncard = 4) (hQ' : Q'.rank = 3)
    (hQ'4 : (extremePoints ℝ (Q' : Set E)).ncard = 4) (hne : Q ≠ Q')
    (hz : z ∈ extremePoints ℝ (Q : Set E)) (hz' : z' ∈ extremePoints ℝ (Q' : Set E))
    (hzQ' : z ∉ (Q' : Set E)) (hz'Q : z' ∉ (Q : Set E)) :
    IsEdge K z z' ↔ ∃ a ∈ (Q : Set E) ∩ Q', IsEdge K z a ∧ IsEdge K z' a := by
  obtain ⟨ι, s, s', -, hrange, hadj, hs, hs', hss, hmQ, hmQ', -⟩ :=
    exists_square_data hK hP hQ hQ4 hQ' hQ'4 hne
  obtain ⟨hzQ, hzK⟩ := mem_extremePoints_face.1 hz
  obtain ⟨hz'Q', hz'K⟩ := mem_extremePoints_face.1 hz'
  obtain ⟨b, rfl⟩ := hrange.symm.subset hzK
  obtain ⟨b', rfl⟩ := hrange.symm.subset hz'K
  have key := prism_level_aux s s' hs hs' hss b b' ((hmQ b).1 hzQ) ((hmQ' b').1 hz'Q')
    (fun h ↦ hzQ' ((hmQ' b).2 h)) (fun h ↦ hz'Q ((hmQ b').2 h))
  rw [hadj, key]
  constructor
  · rintro ⟨c, hc, hc', h1, h2⟩
    exact ⟨ι c, ⟨(hmQ c).2 hc, (hmQ' c).2 hc'⟩, (hadj b c).2 h1, (hadj b' c).2 h2⟩
  · rintro ⟨a, ha, e1, e2⟩
    obtain ⟨c, rfl⟩ := hrange.symm.subset e1.mem_extremePoints_right
    exact ⟨c, (hmQ c).1 ha.1, (hmQ' c).1 ha.2, (hadj b c).1 e1, (hadj b' c).1 e2⟩

/-! ### Facets of negative moment -/

namespace PolytopeSet

/-- The ridge-moment step: a three-polytope with at most six vertices has at
most one more vertex than facets (`2 (f₂ - 4) ≥ f₀ - 4`). -/
theorem ncard_extremePoints_le_natCard_facets_add_one (hK : PolytopeSet K)
    (h3 : finrank ℝ (vectorSpan ℝ K) = 3) (h6 : (extremePoints ℝ K).ncard ≤ 6) :
    (extremePoints ℝ K).ncard ≤ Nat.card {G : Face K // G.rank = 3} + 1 := by
  have h := hK.ridgeMoment_nonneg_of_finrank_eq_three h3
  omega

/-- Negative moment lemma, (i) ⇒ (iii): a three-polytope with at most six vertices and fewer facets
than vertices has the type of the triangular prism `Δ₂ × Δ₁`. The ridge moment gives `6` vertices
and
`5` facets, and `PolytopeSet.combEquiv_prism_of_counts` recognises the prism. -/
theorem combEquiv_prism_of_natCard_facets_lt (hK : PolytopeSet K)
    (h3 : finrank ℝ (vectorSpan ℝ K) = 3) (h6 : (extremePoints ℝ K).ncard ≤ 6)
    (hlt : Nat.card {G : Face K // G.rank = 3} < (extremePoints ℝ K).ncard) :
    CombEquiv K (simplexModel 2 ×ˢ simplexModel 1) := by
  have h := hK.ridgeMoment_nonneg_of_finrank_eq_three h3
  exact hK.combEquiv_prism_of_counts h3 (by omega) (by omega)

end PolytopeSet

end KalaiD5
