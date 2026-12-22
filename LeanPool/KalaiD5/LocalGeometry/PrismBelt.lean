/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.FlagFibres
public import LeanPool.KalaiD5.Counting.LowDimEuler
public import LeanPool.KalaiD5.LocalGeometry.PrismFaces
public import LeanPool.KalaiD5.Rigidity.Induced

/-!
# Three square-adjacent prisms

Let `X` be a polytope of dimension `4` and `P 0, P 1, P 2` facets (faces of rank `4`) of the type
`Δ₂ × Δ₁` of a triangular prism such that `P i ∩ P j` is a square (a face of rank `3` with `4`
vertices) for `i ≠ j`. Write `S = ⋃ i, V(P i)` (the *core*) and `L = ⋂ i, P i`; both are written
inline in the statements. Distinctness of the `P i` is a conclusion: `P i = P j` would make
`P i ∩ P j` a face of rank `4`.
* (a) `PolytopeSet.exists_edge_eq_iInter_prisms`: `L` is an edge. The squares `P i ∩ P j` and
  `P i ∩ P k` differ, since a `2`-face lies in only two facets (`natCard_facets_ge_ridge`), so they
  are two squares of the prism `P i` and meet in an edge (`CombEquiv.prism_inter_squares`).
* (b) `PolytopeSet.mem_or_mem_of_mem_iUnion_prisms`: as `V(P i) = V(P i ∩ P j) ∪ V(P i ∩ P k)`, a
  vertex of `S` lies in at least two of the `P i`; hence `PolytopeSet.exists_prism_mem_mem`.
  `PolytopeSet.ncard_iUnion_extremePoints_prisms`: `|S| = 18 - 12 + 2 = 8` by inclusion-exclusion.
* (c) `PolytopeSet.natCard_edges_subset_iUnion_prisms`: the edges with both vertices in `S` are
  the edges of the three prisms; `27 - 12 + 1 = 16` by inclusion-exclusion.
* The base map (used in (d) and (e)): a vertex of `S` off `P k` has exactly one neighbour on `L`
  (`PolytopeSet.existsUnique_isEdge_of_notMem_prisms`); two vertices of `S` off the same `P k` are
  adjacent with different neighbours on `L` (`PolytopeSet.isEdge_of_notMem_prisms`); vertices off
  two different prisms are adjacent iff they have a common neighbour on `L`
  (`PolytopeSet.isEdge_iff_exists_of_notMem_prisms`). These are
  `CombEquiv.prism_existsUnique_neighbour`, `prism_opposite` and `prism_level` in a prism
  containing both vertices, transferred to `X` by `isEdge_face_iff`.
* (e) `PolytopeSet.exists_prism_mem_of_not_isEdge`: an induced two-edge path in `S` lies in a
  prism. The hypothesis `x ≠ z` of the original form is not needed (named `_hxz`).

Part (d), the labelling `K₄ □ K₂`, is `PolytopeSet.exists_labelling_iUnion_prisms` in
`KalaiD5/LocalGeometry/PrismBeltLabelling.lean`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E} {x y z : E}

/-! ### Bookkeeping -/

/-- Inclusion-exclusion for three finite sets. -/
private theorem ncard_union_union_add {α : Type*} {A B C : Set α} (hA : A.Finite)
    (hB : B.Finite) (hC : C.Finite) :
    (A ∪ B ∪ C).ncard + (A ∩ B).ncard + (A ∩ C).ncard + (B ∩ C).ncard =
      A.ncard + B.ncard + C.ncard + (A ∩ B ∩ C).ncard := by
  have h1 := ncard_union_add_ncard_inter (A ∪ B) C (hA.union hB) hC
  have h2 := ncard_union_add_ncard_inter A B hA hB
  have h3 := ncard_union_add_ncard_inter (A ∩ C) (B ∩ C) (hA.inter_of_left C) (hB.inter_of_left C)
  have e2 : A ∩ C ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext w
    simp only [mem_inter_iff]
    tauto
  rw [← union_inter_distrib_right, e2] at h3
  omega

private theorem iUnion_fin_three {α : Type*} (s : Fin 3 → Set α) :
    ⋃ i, s i = s 0 ∪ s 1 ∪ s 2 := by
  ext
  simp [Fin.exists_fin_succ, or_assoc]

private theorem iInter_fin_three {α : Type*} (s : Fin 3 → Set α) :
    ⋂ i, s i = s 0 ∩ s 1 ∩ s 2 := by
  ext
  simp [Fin.forall_fin_succ, and_assoc]

private theorem fin_three_eq_or : ∀ i j k m : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    m = i ∨ m = j ∨ m = k := by
  decide

private theorem fin_three_exists_ne : ∀ k l : Fin 3, ∃ m, m ≠ k ∧ m ≠ l := by
  decide

/-- The vertices of a face `G` of `X` are the vertices of `X` in `G`. -/
private theorem mem_extremePoints_iff {G : Set E} (hG : IsFaceOf G X) {w : E} :
    w ∈ extremePoints ℝ G ↔ w ∈ G ∧ w ∈ extremePoints ℝ X := by
  rw [hG.extremePoints_eq]
  rfl

private theorem isFaceOf_coe (F : Face X) : IsFaceOf (F : Set E) X :=
  F.isFaceOf

namespace PolytopeSet

/-! ### Set identities for the prisms -/

private theorem inter_inter_eq_iInter {P : Fin 3 → Face X} {i j k : Fin 3} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    (P i : Set E) ∩ P j ∩ ((P i : Set E) ∩ P k) = ⋂ m, (P m : Set E) := by
  ext w
  simp only [mem_inter_iff, mem_iInter]
  refine ⟨fun ⟨⟨h1, h2⟩, _, h3⟩ m ↦ ?_, fun h ↦ ⟨⟨h i, h j⟩, h i, h k⟩⟩
  rcases fin_three_eq_or i j k m hij hik hjk with rfl | rfl | rfl <;> assumption

private theorem isFaceOf_iInter (P : Fin 3 → Face X) : IsFaceOf (⋂ m, (P m : Set E)) X := by
  rw [← inter_inter_eq_iInter (P := P) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
    (by decide)]
  exact ((P 0).isFaceOf.inter (P 1).isFaceOf).inter ((P 0).isFaceOf.inter (P 2).isFaceOf)

private theorem mem_extremePoints_of_mem_core {P : Fin 3 → Face X}
    (hx : x ∈ ⋃ i, extremePoints ℝ (P i : Set E)) : x ∈ extremePoints ℝ X := by
  obtain ⟨m, hm⟩ := mem_iUnion.1 hx
  exact ((mem_extremePoints_iff (P m).isFaceOf).1 hm).2

/-! ### The common hypotheses -/

variable (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (P : Fin 3 → Face X)
  (hP : ∀ i, (P i).rank = 4 ∧
    CombEquiv ((P i : Face X) : Set E) (simplexModel 2 ×ˢ simplexModel 1))
  (hQ : ∀ i j, i ≠ j → ∃ C : Face X, C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
    (C : Set E) = (P i : Set E) ∩ P j)

include hP hQ in
/-- The prisms are pairwise distinct: `P i ∩ P i = P i` has rank `4`, not `3`. -/
private theorem prism_injective : Function.Injective P := by
  intro i j hij
  by_contra hne
  obtain ⟨C, hC, -, hCe⟩ := hQ i j hne
  rw [hij, inter_self] at hCe
  have h := (hP j).1
  rw [← (SetLike.coe_injective hCe : C = P j)] at h
  omega

include hX h4 hP hQ

/-- For distinct `i, j, k` the squares `P i ∩ P j` and `P i ∩ P k` differ: otherwise this `2`-face
would lie in the three facets `P i, P j, P k`, against `natCard_facets_ge_ridge`. -/
private theorem inter_ne_inter {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (P i : Set E) ∩ P j ≠ (P i : Set E) ∩ P k := by
  intro he
  obtain ⟨C, hC, -, hCe⟩ := hQ i j hij
  have hle : ∀ m, C ≤ P m := by
    intro m
    change (C : Set E) ⊆ P m
    rcases fin_three_eq_or i j k m hij hik hjk with rfl | rfl | rfl
    · exact hCe ▸ inter_subset_left
    · exact hCe ▸ inter_subset_right
    · exact (hCe.trans he) ▸ inter_subset_right
  have := hX.finite_face
  have hcard := Nat.card_le_card_of_injective
    (fun m : Fin 3 ↦ (⟨P m, hle m, (hP m).1⟩ : {F : Face X // C ≤ F ∧ F.rank = 2 + 2}))
    fun m n hmn ↦ prism_injective P hP hQ (congrArg Subtype.val hmn)
  rw [hX.natCard_facets_ge_ridge h4 C hC, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  omega

/-- For distinct `i, j, k`, the squares `P i ∩ P j` and `P i ∩ P k` as two distinct squares of the
prism `P i` (`Face.exists_ofFace_eq`, `Face.rank_ofFace`). -/
private theorem exists_squares {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ C C' : Face (P i : Set E), C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
      C'.rank = 3 ∧ (extremePoints ℝ (C' : Set E)).ncard = 4 ∧ C ≠ C' ∧
      (C : Set E) = (P i : Set E) ∩ P j ∧ (C' : Set E) = (P i : Set E) ∩ P k := by
  obtain ⟨D, hD, hD4, hDe⟩ := hQ i j hij
  obtain ⟨D', hD', hD'4, hD'e⟩ := hQ i k hik
  obtain ⟨C, hC⟩ := Face.exists_ofFace_eq (P i) D (hDe ▸ inter_subset_left)
  obtain ⟨C', hC'⟩ := Face.exists_ofFace_eq (P i) D' (hD'e ▸ inter_subset_left)
  have e : (C : Set E) = D := by rw [← hC]; rfl
  have e' : (C' : Set E) = D' := by rw [← hC']; rfl
  have r := Face.rank_ofFace (P i) C
  have r' := Face.rank_ofFace (P i) C'
  rw [hC, hD] at r
  rw [hC', hD'] at r'
  refine ⟨C, C', r.symm, e ▸ hD4, r'.symm, e' ▸ hD'4, fun h ↦ ?_, e.trans hDe, e'.trans hD'e⟩
  exact inter_ne_inter hX h4 P hP hQ hij hik hjk (by rw [← hDe, ← hD'e, ← e, ← e', h])

/-- **Part (a)**: three triangular-prism facets of a four-polytope meeting pairwise in
squares have an edge as their common intersection. The squares `P 0 ∩ P 1` and `P 0 ∩ P 2` are
distinct squares of the prism `P 0`, which meet in an edge (`CombEquiv.prism_inter_squares`). -/
theorem exists_edge_eq_iInter_prisms :
    ∃ L : Face X, L.rank = 2 ∧ (L : Set E) = ⋂ i, (P i : Set E) := by
  obtain ⟨C, C', hC, hC4, hC', hC'4, hne, hCe, hC'e⟩ :=
    exists_squares hX h4 P hP hQ (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  obtain ⟨L, hL, hLe⟩ := CombEquiv.prism_inter_squares ((P 0).isFaceOf.polytopeSet hX) (hP 0).2
    hC hC4 hC' hC'4 hne
  refine ⟨(P 0).ofFace L, hL, ?_⟩
  rw [Face.coe_ofFace, hLe, hCe, hC'e]
  exact inter_inter_eq_iInter (by decide) (by decide) (by decide)

/-! ### Local facts at one prism -/

section Local

variable {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
include hij hik hjk

/-- `V(P i) = V(P i ∩ P j) ∪ V(P i ∩ P k)` (`CombEquiv.prism_extremePoints_eq_union_squares`). -/
private theorem extremePoints_eq_union :
    extremePoints ℝ (P i : Set E) =
      extremePoints ℝ ((P i : Set E) ∩ P j) ∪ extremePoints ℝ ((P i : Set E) ∩ P k) := by
  obtain ⟨C, C', hC, hC4, hC', hC'4, hne, hCe, hC'e⟩ := exists_squares hX h4 P hP hQ hij hik hjk
  rw [← hCe, ← hC'e]
  exact CombEquiv.prism_extremePoints_eq_union_squares ((P i).isFaceOf.polytopeSet hX) (hP i).2
    hC hC4 hC' hC'4 hne

/-- A vertex of `P i` off `P k` has exactly one neighbour on `L = ⋂ m, P m`
(`CombEquiv.prism_existsUnique_neighbour`). -/
private theorem neighbour (hz : z ∈ extremePoints ℝ (P i : Set E)) (hzk : z ∉ (P k : Set E)) :
    ∃! a, a ∈ extremePoints ℝ (⋂ m, (P m : Set E)) ∧ IsEdge X z a := by
  obtain ⟨C, C', hC, hC4, hC', hC'4, hne, hCe, hC'e⟩ := exists_squares hX h4 P hP hQ hij hik hjk
  have h := CombEquiv.prism_existsUnique_neighbour (K := (P i : Set E))
    ((P i).isFaceOf.polytopeSet hX) (hP i).2 hC hC4 hC' hC'4 hne hz (fun h ↦ hzk (hC'e ▸ h.2).2)
  rw [hCe, hC'e, inter_inter_eq_iInter hij hik hjk] at h
  refine (existsUnique_congr fun a ↦ and_congr_right fun ha ↦ ?_).1 h
  exact isEdge_face_iff (P i) hz.1
    (mem_iInter.1 ((mem_extremePoints_iff (isFaceOf_iInter P)).1 ha).1 i)

/-- The two vertices of `P i ∩ P j` off `P k` are adjacent and have no common neighbour on `L`
(`CombEquiv.prism_opposite`). -/
private theorem opposite {z' : E} (hz : z ∈ extremePoints ℝ ((P i : Set E) ∩ P j))
    (hz' : z' ∈ extremePoints ℝ ((P i : Set E) ∩ P j)) (hzk : z ∉ (P k : Set E))
    (hz'k : z' ∉ (P k : Set E)) (hzz' : z ≠ z') :
    IsEdge X z z' ∧ ∀ a ∈ ⋂ m, (P m : Set E), ¬ (IsEdge X z a ∧ IsEdge X z' a) := by
  obtain ⟨C, C', hC, hC4, hC', hC'4, hne, hCe, hC'e⟩ := exists_squares hX h4 P hP hQ hij hik hjk
  have hzi : z ∈ (P i : Set E) := hz.1.1
  have hz'i : z' ∈ (P i : Set E) := hz'.1.1
  obtain ⟨h1, h2⟩ := CombEquiv.prism_opposite (K := (P i : Set E))
    ((P i).isFaceOf.polytopeSet hX) (hP i).2 hC hC4 hC' hC'4 hne (hCe ▸ hz) (hCe ▸ hz')
    (fun h ↦ hzk (hC'e ▸ h).2) (fun h ↦ hz'k (hC'e ▸ h).2) hzz'
  rw [hCe, hC'e, inter_inter_eq_iInter hij hik hjk] at h2
  refine ⟨(isEdge_face_iff (P i) hzi hz'i).1 h1, fun a ha ⟨e1, e2⟩ ↦ h2 a ha ⟨?_, ?_⟩⟩
  · exact (isEdge_face_iff (P i) hzi (mem_iInter.1 ha i)).2 e1
  · exact (isEdge_face_iff (P i) hz'i (mem_iInter.1 ha i)).2 e2

/-- A vertex of `P i ∩ P j` off `P k` and a vertex of `P i ∩ P k` off `P j` are adjacent iff they
have a common neighbour on `L` (`CombEquiv.prism_level`). -/
private theorem level {z' : E} (hz : z ∈ extremePoints ℝ ((P i : Set E) ∩ P j))
    (hz' : z' ∈ extremePoints ℝ ((P i : Set E) ∩ P k)) (hzk : z ∉ (P k : Set E))
    (hz'j : z' ∉ (P j : Set E)) :
    IsEdge X z z' ↔ ∃ a ∈ ⋂ m, (P m : Set E), IsEdge X z a ∧ IsEdge X z' a := by
  obtain ⟨C, C', hC, hC4, hC', hC'4, hne, hCe, hC'e⟩ := exists_squares hX h4 P hP hQ hij hik hjk
  have hzi : z ∈ (P i : Set E) := hz.1.1
  have hz'i : z' ∈ (P i : Set E) := hz'.1.1
  have h := CombEquiv.prism_level (K := (P i : Set E)) ((P i).isFaceOf.polytopeSet hX) (hP i).2
    hC hC4 hC' hC'4 hne (hCe ▸ hz) (hC'e ▸ hz') (fun h ↦ hzk (hC'e ▸ h).2)
    (fun h ↦ hz'j (hCe ▸ h).2)
  rw [hCe, hC'e, inter_inter_eq_iInter hij hik hjk, isEdge_face_iff (P i) hzi hz'i] at h
  rw [h]
  exact exists_congr fun a ↦ and_congr_right fun ha ↦
    and_congr (isEdge_face_iff (P i) hzi (mem_iInter.1 ha i))
      (isEdge_face_iff (P i) hz'i (mem_iInter.1 ha i))

end Local

/-! ### The core `S = ⋃ i, V(P i)`: parts (b) and (c) -/

/-- **Part (b)**: every vertex of the core `⋃ i, V(P i)` lies in at least two of the
prisms: in a prism `P m` containing it, `V(P m) = V(P m ∩ P k) ∪ V(P m ∩ P l)`. -/
theorem mem_or_mem_of_mem_iUnion_prisms (hx : x ∈ ⋃ i, extremePoints ℝ (P i : Set E))
    {k l : Fin 3} (hkl : k ≠ l) : x ∈ (P k : Set E) ∨ x ∈ (P l : Set E) := by
  obtain ⟨m, hm⟩ := mem_iUnion.1 hx
  by_cases hmk : m = k
  · exact Or.inl (hmk ▸ hm.1)
  by_cases hml : m = l
  · exact Or.inr (hml ▸ hm.1)
  rw [extremePoints_eq_union hX h4 P hP hQ hmk hml hkl] at hm
  rcases hm with h | h
  · exact Or.inl h.1.2
  · exact Or.inr h.1.2

/-- **Part (b)**: any two vertices of the core `⋃ i, V(P i)` lie in a common prism. -/
theorem exists_prism_mem_mem (hx : x ∈ ⋃ i, extremePoints ℝ (P i : Set E))
    (hy : y ∈ ⋃ i, extremePoints ℝ (P i : Set E)) :
    ∃ i, x ∈ (P i : Set E) ∧ y ∈ (P i : Set E) := by
  by_cases h : ∀ k, x ∈ (P k : Set E)
  · obtain ⟨m, hm⟩ := mem_iUnion.1 hy
    exact ⟨m, h m, hm.1⟩
  obtain ⟨k, hk⟩ := not_forall.1 h
  obtain ⟨i, hik, -⟩ := fin_three_exists_ne k k
  obtain ⟨j, hjk, hji⟩ := fin_three_exists_ne k i
  have hxi := (mem_or_mem_of_mem_iUnion_prisms hX h4 P hP hQ hx hik.symm).resolve_left hk
  have hxj := (mem_or_mem_of_mem_iUnion_prisms hX h4 P hP hQ hx hjk.symm).resolve_left hk
  rcases mem_or_mem_of_mem_iUnion_prisms hX h4 P hP hQ hy hji.symm with h | h
  · exact ⟨i, hxi, h⟩
  · exact ⟨j, hxj, h⟩

/-- **Part (b)**: the core `⋃ i, V(P i)` has `8` vertices, by inclusion-exclusion
`6 · 3 - 4 · 3 + 2`: `V(P i) ∩ V(P j) = V(P i ∩ P j)` has `4` elements and
`V(P 0) ∩ V(P 1) ∩ V(P 2)` is the pair of vertices of the edge `⋂ i, P i`. -/
theorem ncard_iUnion_extremePoints_prisms :
    (⋃ i, extremePoints ℝ (P i : Set E)).ncard = 8 := by
  obtain ⟨L, hL, hLe⟩ := exists_edge_eq_iInter_prisms hX h4 P hP hQ
  obtain ⟨a₀, -, b₀, -, hab, hseg⟩ := (Face.rank_eq_two_iff hX L).1 hL
  have hfin : ∀ m, (extremePoints ℝ (P m : Set E)).Finite := fun m ↦
    ((P m).isFaceOf.polytopeSet hX).extremePoints_finite
  have h6 : ∀ m, (extremePoints ℝ (P m : Set E)).ncard = 6 := fun m ↦
    (CombEquiv.prism_faces ((P m).isFaceOf.polytopeSet hX) (hP m).2).2.1
  have h4' : ∀ i j, i ≠ j →
      (extremePoints ℝ (P i : Set E) ∩ extremePoints ℝ (P j : Set E)).ncard = 4 := by
    intro i j hij
    obtain ⟨C, -, hC4, hC⟩ := hQ i j hij
    rw [← (isFaceOf_coe (P i)).extremePoints_inter (isFaceOf_coe (P j)), ← hC, hC4]
  have h2 : (extremePoints ℝ (P 0 : Set E) ∩ extremePoints ℝ (P 1 : Set E) ∩
      extremePoints ℝ (P 2 : Set E)).ncard = 2 := by
    rw [← (isFaceOf_coe (P 0)).extremePoints_inter (isFaceOf_coe (P 1)),
      ← ((isFaceOf_coe (P 0)).inter (isFaceOf_coe (P 1))).extremePoints_inter (isFaceOf_coe (P 2)),
      show (P 0 : Set E) ∩ P 1 ∩ P 2 = ⋂ m, (P m : Set E) from
        (iInter_fin_three fun m ↦ (P m : Set E)).symm, ← hLe,
      hseg, extremePoints_segment, ncard_pair hab]
  have h := ncard_union_union_add (hfin 0) (hfin 1) (hfin 2)
  rw [h6 0, h6 1, h6 2, h4' 0 1 (by decide), h4' 0 2 (by decide), h4' 1 2 (by decide), h2] at h
  rw [iUnion_fin_three]
  omega

/-- **Part (c)**: the edges of `X` with both vertices in the core `⋃ i, V(P i)` are the
edges of the three prisms, and there are `16` of them: each prism has `9` edges, two prisms share
the `4` edges of their common square, and the three share only the edge `⋂ i, P i`. -/
theorem natCard_edges_subset_iUnion_prisms :
    Nat.card {K : Face X // K.rank = 2 ∧
      extremePoints ℝ (K : Set E) ⊆ ⋃ i, extremePoints ℝ (P i : Set E)} = 16 := by
  have := hX.finite_face
  obtain ⟨L, hL2, hL⟩ := exists_edge_eq_iInter_prisms hX h4 P hP hQ
  set Ed : Fin 3 → Set (Face X) := fun m ↦ {K | (K : Set E) ⊆ P m ∧ K.rank = 2} with hEd
  have hunion : {K : Face X | K.rank = 2 ∧
      extremePoints ℝ (K : Set E) ⊆ ⋃ i, extremePoints ℝ (P i : Set E)} = Ed 0 ∪ Ed 1 ∪ Ed 2 := by
    rw [← iUnion_fin_three Ed]
    ext K
    simp only [hEd, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨hK2, hKS⟩
      obtain ⟨v, -, w, -, -, hK⟩ := (Face.rank_eq_two_iff hX K).1 hK2
      have hext : extremePoints ℝ (K : Set E) = {v, w} := by rw [hK, extremePoints_segment]
      obtain ⟨m, hvm, hwm⟩ := exists_prism_mem_mem hX h4 P hP hQ
        (hKS (by rw [hext]; exact mem_insert v {w}))
        (hKS (by rw [hext]; exact mem_insert_of_mem v rfl))
      exact ⟨m, hK ▸ (P m).isFaceOf.convex.segment_subset hvm hwm, hK2⟩
    · rintro ⟨m, hKm, hK2⟩
      refine ⟨hK2, fun w hw ↦ mem_iUnion.2 ⟨m, ?_⟩⟩
      obtain ⟨hwK, hwX⟩ := (mem_extremePoints_iff K.isFaceOf).1 hw
      exact (mem_extremePoints_iff (P m).isFaceOf).2 ⟨hKm hwK, hwX⟩
  have h9 : ∀ m, (Ed m).ncard = 9 := fun m ↦
    (Nat.card_coe_set_eq (Ed m)).symm.trans ((Face.natCard_rank_eq (P m) 2).symm.trans
      (CombEquiv.prism_faces ((P m).isFaceOf.polytopeSet hX) (hP m).2).2.2.1)
  have h4' : ∀ i j, i ≠ j → (Ed i ∩ Ed j).ncard = 4 := by
    intro i j hij
    obtain ⟨C, hC3, hC4, hC⟩ := hQ i j hij
    have e : Ed i ∩ Ed j = {K : Face X | (K : Set E) ⊆ C ∧ K.rank = 2} := by
      ext K
      simp only [hEd, mem_inter_iff, mem_ofPred_eq, hC, subset_inter_iff]
      tauto
    rw [e, ← Nat.card_coe_set_eq, ← hC4]
    exact (hX.ncard_extremePoints_eq_natCard_edges hC3).symm
  have h1 : (Ed 0 ∩ Ed 1 ∩ Ed 2).ncard = 1 := by
    have hsub : ∀ m, (L : Set E) ⊆ P m := fun m ↦ hL ▸ iInter_subset _ m
    have e : Ed 0 ∩ Ed 1 ∩ Ed 2 = {L} := by
      ext K
      simp only [hEd, mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨⟨⟨h0, -⟩, h1, -⟩, h2, hK2⟩
        have hle : K ≤ L := by
          change (K : Set E) ⊆ L
          rw [hL, iInter_fin_three]
          exact subset_inter (subset_inter h0 h1) h2
        exact eq_of_le_of_not_lt hle fun hlt ↦
          ((Face.rank_strictMono hX) hlt).ne (hK2.trans hL2.symm)
      · rintro rfl
        exact ⟨⟨⟨hsub 0, hL2⟩, hsub 1, hL2⟩, hsub 2, hL2⟩
    rw [e, ncard_singleton]
  have h := ncard_union_union_add (toFinite (Ed 0)) (toFinite (Ed 1)) (toFinite (Ed 2))
  rw [h9 0, h9 1, h9 2, h4' 0 1 (by decide), h4' 0 2 (by decide), h4' 1 2 (by decide), h1] at h
  change Nat.card ↥{K : Face X | K.rank = 2 ∧
    extremePoints ℝ (K : Set E) ⊆ ⋃ i, extremePoints ℝ (P i : Set E)} = 16
  rw [Nat.card_coe_set_eq, hunion]
  omega

/-! ### The base map and induced two-edge paths: part (e) -/

/-- **Part (d), the base map**: a vertex `x` of the core off the prism `P k` has exactly
one neighbour on the common edge `⋂ i, P i` (`CombEquiv.prism_existsUnique_neighbour` in a prism
`P m` containing `x`). -/
theorem existsUnique_isEdge_of_notMem_prisms (hx : x ∈ ⋃ i, extremePoints ℝ (P i : Set E))
    {k : Fin 3} (hxk : x ∉ (P k : Set E)) :
    ∃! a, a ∈ extremePoints ℝ (⋂ i, (P i : Set E)) ∧ IsEdge X x a := by
  obtain ⟨m, hm⟩ := mem_iUnion.1 hx
  have hmk : m ≠ k := fun h ↦ hxk (h ▸ hm.1)
  obtain ⟨j, hjm, hjk⟩ := fin_three_exists_ne m k
  exact neighbour hX h4 P hP hQ hjm.symm hmk hjk hm hxk

/-- A vertex of the core off `P k` is a vertex of the square `P i ∩ P j`, where
`{i, j, k} = {0, 1, 2}`. -/
private theorem mem_extremePoints_inter_of_notMem (hx : x ∈ ⋃ i, extremePoints ℝ (P i : Set E))
    {i j k : Fin 3} (hik : i ≠ k) (hjk : j ≠ k) (hxk : x ∉ (P k : Set E)) :
    x ∈ extremePoints ℝ ((P i : Set E) ∩ P j) :=
  (mem_extremePoints_iff ((P i).isFaceOf.inter (P j).isFaceOf)).2
    ⟨⟨(mem_or_mem_of_mem_iUnion_prisms hX h4 P hP hQ hx hik.symm).resolve_left hxk,
      (mem_or_mem_of_mem_iUnion_prisms hX h4 P hP hQ hx hjk.symm).resolve_left hxk⟩,
      mem_extremePoints_of_mem_core hx⟩

/-- **Part (d)**: two distinct vertices of the core off the same prism `P k` are
adjacent and have no common neighbour on the common edge `⋂ i, P i` (`CombEquiv.prism_opposite`). -/
theorem isEdge_of_notMem_prisms (hx : x ∈ ⋃ i, extremePoints ℝ (P i : Set E))
    (hy : y ∈ ⋃ i, extremePoints ℝ (P i : Set E)) {k : Fin 3} (hxk : x ∉ (P k : Set E))
    (hyk : y ∉ (P k : Set E)) (hxy : x ≠ y) :
    IsEdge X x y ∧ ∀ a ∈ ⋂ i, (P i : Set E), ¬ (IsEdge X x a ∧ IsEdge X y a) := by
  obtain ⟨i, hik, -⟩ := fin_three_exists_ne k k
  obtain ⟨j, hjk, hji⟩ := fin_three_exists_ne k i
  exact opposite hX h4 P hP hQ hji.symm hik hjk
    (mem_extremePoints_inter_of_notMem hX h4 P hP hQ hx hik hjk hxk)
    (mem_extremePoints_inter_of_notMem hX h4 P hP hQ hy hik hjk hyk) hxk hyk hxy

/-- **Part (d)**: a vertex `x` of the core off `P k` and a vertex `y` off `P l`, where
`k ≠ l`, are adjacent iff they have a common neighbour on the common edge `⋂ i, P i`
(`CombEquiv.prism_level` in the third prism). -/
theorem isEdge_iff_exists_of_notMem_prisms (hx : x ∈ ⋃ i, extremePoints ℝ (P i : Set E))
    (hy : y ∈ ⋃ i, extremePoints ℝ (P i : Set E)) {k l : Fin 3} (hkl : k ≠ l)
    (hxk : x ∉ (P k : Set E)) (hyl : y ∉ (P l : Set E)) :
    IsEdge X x y ↔ ∃ a ∈ ⋂ i, (P i : Set E), IsEdge X x a ∧ IsEdge X y a := by
  obtain ⟨m, hmk, hml⟩ := fin_three_exists_ne k l
  exact level hX h4 P hP hQ hml hmk hkl.symm
    (mem_extremePoints_inter_of_notMem hX h4 P hP hQ hx hmk hkl.symm hxk)
    (mem_extremePoints_inter_of_notMem hX h4 P hP hQ hy hml hkl hyl) hxk hyl

/-- Three vertices of the core, two of them off the same prism `P k`, lie in a common prism. -/
private theorem exists_prism_mem_of_notMem (hx : x ∈ ⋃ i, extremePoints ℝ (P i : Set E))
    (hy : y ∈ ⋃ i, extremePoints ℝ (P i : Set E)) (hz : z ∈ ⋃ i, extremePoints ℝ (P i : Set E))
    {k : Fin 3} (hxk : x ∉ (P k : Set E)) (hyk : y ∉ (P k : Set E)) :
    ∃ i, x ∈ (P i : Set E) ∧ y ∈ (P i : Set E) ∧ z ∈ (P i : Set E) := by
  obtain ⟨i, hik, -⟩ := fin_three_exists_ne k k
  obtain ⟨j, hjk, hji⟩ := fin_three_exists_ne k i
  have hxy : ∀ m, m ≠ k → x ∈ (P m : Set E) ∧ y ∈ (P m : Set E) := fun m hm ↦
    ⟨(mem_or_mem_of_mem_iUnion_prisms hX h4 P hP hQ hx hm.symm).resolve_left hxk,
      (mem_or_mem_of_mem_iUnion_prisms hX h4 P hP hQ hy hm.symm).resolve_left hyk⟩
  rcases mem_or_mem_of_mem_iUnion_prisms hX h4 P hP hQ hz hji.symm with h | h
  · exact ⟨i, (hxy i hik).1, (hxy i hik).2, h⟩
  · exact ⟨j, (hxy j hjk).1, (hxy j hjk).2, h⟩

/-- **Part (e)**: if `x, y, z` are vertices of the core, `[x, y]` and `[y, z]` are edges
and `[x, z]` is not, then `x, y, z` lie in a common prism. Otherwise each of them lies off a
different prism, and by the base map `[x, y]`, `[y, z]` force `x` and `z` to have the same neighbour
on `⋂ i, P i`, which makes `[x, z]` an edge. The hypothesis `x ≠ z` is not needed. -/
theorem exists_prism_mem_of_not_isEdge (hx : x ∈ ⋃ i, extremePoints ℝ (P i : Set E))
    (hy : y ∈ ⋃ i, extremePoints ℝ (P i : Set E)) (hz : z ∈ ⋃ i, extremePoints ℝ (P i : Set E))
    (hxy : IsEdge X x y) (hyz : IsEdge X y z) (_hxz : x ≠ z) (hn : ¬ IsEdge X x z) :
    ∃ i, x ∈ (P i : Set E) ∧ y ∈ (P i : Set E) ∧ z ∈ (P i : Set E) := by
  by_contra h
  obtain ⟨k, hxk⟩ : ∃ k, x ∉ (P k : Set E) := by
    by_contra hk
    obtain ⟨i, hyi, hzi⟩ := exists_prism_mem_mem hX h4 P hP hQ hy hz
    exact h ⟨i, not_exists_not.1 hk i, hyi, hzi⟩
  obtain ⟨l, hyl⟩ : ∃ l, y ∉ (P l : Set E) := by
    by_contra hl
    obtain ⟨i, hxi, hzi⟩ := exists_prism_mem_mem hX h4 P hP hQ hx hz
    exact h ⟨i, hxi, not_exists_not.1 hl i, hzi⟩
  obtain ⟨m, hzm⟩ : ∃ m, z ∉ (P m : Set E) := by
    by_contra hm
    obtain ⟨i, hxi, hyi⟩ := exists_prism_mem_mem hX h4 P hP hQ hx hy
    exact h ⟨i, hxi, hyi, not_exists_not.1 hm i⟩
  have hkl : k ≠ l := by
    rintro rfl
    obtain ⟨i, h1, h2, h3⟩ := exists_prism_mem_of_notMem hX h4 P hP hQ hx hy hz hxk hyl
    exact h ⟨i, h1, h2, h3⟩
  have hlm : l ≠ m := by
    rintro rfl
    obtain ⟨i, h1, h2, h3⟩ := exists_prism_mem_of_notMem hX h4 P hP hQ hy hz hx hyl hzm
    exact h ⟨i, h3, h1, h2⟩
  have hkm : k ≠ m := by
    rintro rfl
    obtain ⟨i, h1, h2, h3⟩ := exists_prism_mem_of_notMem hX h4 P hP hQ hx hz hy hxk hzm
    exact h ⟨i, h1, h3, h2⟩
  obtain ⟨a, ha, hxa, hya⟩ :=
    (isEdge_iff_exists_of_notMem_prisms hX h4 P hP hQ hx hy hkl hxk hyl).1 hxy
  obtain ⟨b, hb, hyb, hzb⟩ :=
    (isEdge_iff_exists_of_notMem_prisms hX h4 P hP hQ hy hz hlm hyl hzm).1 hyz
  have hab : a = b := (existsUnique_isEdge_of_notMem_prisms hX h4 P hP hQ hy hyl).unique
    ⟨(mem_extremePoints_iff (isFaceOf_iInter P)).2 ⟨ha, hya.mem_extremePoints_right⟩, hya⟩
    ⟨(mem_extremePoints_iff (isFaceOf_iInter P)).2 ⟨hb, hyb.mem_extremePoints_right⟩, hyb⟩
  exact hn ((isEdge_iff_exists_of_notMem_prisms hX h4 P hP hQ hx hz hkm hxk hzm).2
    ⟨a, ha, hxa, hab ▸ hzb⟩)

end PolytopeSet

end KalaiD5
