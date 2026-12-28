/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.TwentySevenLines.RelativePositions

/-!
# Small hexagons of lines

For a skew triple `τ`, the six lines `levelSet 2 τ` meeting exactly two lines of `τ` form a
hexagon (each meets exactly two of the others), and `trihedralPairOf τ = τ ∪ levelSet 2 τ` is the
unique trihedral pair containing `τ` (`subset_trihedralPair_iff`). Here we describe how `τ` is
recovered from the hexagon, and the hexagons formed of two disjoint skew triples.

## Main results

* `levelSet_two_inverse`: `τ` is the set of the lines outside `levelSet 2 τ` meeting exactly four
  of its lines; each line of `τ` is skew to exactly two lines of the hexagon, which are
  antipodal in it (skew, with no common neighbour in the hexagon), and different lines of `τ`
  give different antipodal pairs (diagonals of the hexagon);
* `smallHexagon`: let `t`, `u` be disjoint skew triples whose union is a hexagon (every line of
  `t ∪ u` meets exactly two lines of `t ∪ u`). Then `t ∪ u` lies in a unique trihedral pair `X`,
  the trihedral pair of `t`; `X ∖ (t ∪ u)` is a skew triple, and its three lines correspond to
  the three diagonals of the hexagon as above.

## Implementation notes

The kernel computes on `baseTriple`; the statements are moved by the automorphisms.
-/

@[expose] public section

namespace LeanPool.TwentySevenLines

open Function

/-- The two lines of `S` are antipodal in the hexagon `Y`: skew, with no common neighbour in
`Y`. -/
def IsAntipodalPair (Y S : Finset (Fin 27)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ meetGraph.Adj a b ∧ ∀ w ∈ Y, ¬ (meetGraph.Adj a w ∧ meetGraph.Adj b w)

instance (Y S : Finset (Fin 27)) : Decidable (IsAntipodalPair Y S) := by
  unfold IsAntipodalPair
  infer_instance

/-- The lines of `Y` skew to `z`. -/
def skewIn (Y : Finset (Fin 27)) (z : Fin 27) : Finset (Fin 27) :=
  Y.filter fun y => ¬ meetGraph.Adj z y

theorem skewIn_image (h : meetGraph ≃g meetGraph) (Y : Finset (Fin 27)) (z : Fin 27) :
    skewIn (Y.image h) (h z) = (skewIn Y z).image h := by
  rw [skewIn, skewIn, Finset.filter_image]
  exact congrArg (Finset.image h) (Finset.filter_congr fun _ _ => not_congr h.map_adj_iff)

theorem isAntipodalPair_image (h : meetGraph ≃g meetGraph) (Y S : Finset (Fin 27)) :
    IsAntipodalPair (Y.image h) (S.image h) ↔ IsAntipodalPair Y S := by
  unfold IsAntipodalPair
  simp only [Finset.forall_mem_image, h.injective.ne_iff, h.map_adj_iff]

/-- The lines of `D` correspond to diagonals of the hexagon `Y`: each is skew to exactly two
lines of `Y`, antipodal in `Y`, and different lines give different pairs. -/
def DiagonalsOf (Y D : Finset (Fin 27)) : Prop :=
  (∀ z ∈ D, (skewIn Y z).card = 2 ∧ IsAntipodalPair Y (skewIn Y z)) ∧
    ∀ z ∈ D, ∀ z' ∈ D, skewIn Y z = skewIn Y z' → z = z'

instance (Y D : Finset (Fin 27)) : Decidable (DiagonalsOf Y D) := by
  unfold DiagonalsOf
  infer_instance

theorem diagonalsOf_image (h : meetGraph ≃g meetGraph) (Y D : Finset (Fin 27)) :
    DiagonalsOf (Y.image h) (D.image h) ↔ DiagonalsOf Y D := by
  unfold DiagonalsOf
  simp only [Finset.forall_mem_image, skewIn_image, isAntipodalPair_image,
    Finset.card_image_of_injective _ h.injective, (Finset.image_injective h.injective).eq_iff,
    h.injective.eq_iff]

/-! ## Recovering a skew triple from its hexagon -/

/-- The statement of `levelSet_two_inverse` for one skew triple. -/
def HexagonInverse (τ : Finset (Fin 27)) : Prop :=
  (∀ z, (z ∉ levelSet 2 τ ∧ ((levelSet 2 τ).filter (meetGraph.Adj z)).card = 4) ↔ z ∈ τ) ∧
    DiagonalsOf (levelSet 2 τ) τ

instance (τ : Finset (Fin 27)) : Decidable (HexagonInverse τ) := by
  unfold HexagonInverse
  infer_instance

theorem hexagonInverse_baseTriple_lines : ∀ z, (z ∉ levelSet 2 baseTriple ∧
    ((levelSet 2 baseTriple).filter (meetGraph.Adj z)).card = 4) ↔ z ∈ baseTriple := by
  decide +kernel

theorem hexagonInverse_baseTriple_diagonals : DiagonalsOf (levelSet 2 baseTriple) baseTriple := by
  decide +kernel

theorem hexagonInverse_baseTriple : HexagonInverse baseTriple :=
  ⟨hexagonInverse_baseTriple_lines, hexagonInverse_baseTriple_diagonals⟩

theorem hexagonInverse_image (h : meetGraph ≃g meetGraph) (τ : Finset (Fin 27)) :
    HexagonInverse (τ.image h) ↔ HexagonInverse τ := by
  unfold HexagonInverse
  rw [levelSet_image, diagonalsOf_image, h.surjective.forall]
  simp only [h.injective.mem_finset_image, Finset.filter_image, h.map_adj_iff,
    Finset.card_image_of_injective _ h.injective]

/-- **Recovering a skew triple from its hexagon.** For a skew triple `τ`, the lines outside the
hexagon `levelSet 2 τ` meeting exactly four of its lines are the lines of `τ`; each of them is
skew to exactly two lines of the hexagon, which are antipodal in it, and the three lines of `τ`
give three different antipodal pairs. -/
theorem levelSet_two_inverse {τ : Finset (Fin 27)} (hτ : τ ∈ skewTriples) :
    (∀ z, (z ∉ levelSet 2 τ ∧ ((levelSet 2 τ).filter (meetGraph.Adj z)).card = 4) ↔ z ∈ τ) ∧
      DiagonalsOf (levelSet 2 τ) τ := by
  obtain ⟨h, rfl⟩ := exists_iso_skewTriple hτ
  exact (hexagonInverse_image h baseTriple).2 hexagonInverse_baseTriple

/-! ## Hexagons formed of two skew triples -/

/-- The statement of `smallHexagon` for two skew triples. -/
def ThirdTriple (t u : Finset (Fin 27)) : Prop :=
  trihedralPairOf t \ (t ∪ u) ∈ skewTriples ∧ DiagonalsOf (t ∪ u) (trihedralPairOf t \ (t ∪ u))

instance (t u : Finset (Fin 27)) : Decidable (ThirdTriple t u) := by
  unfold ThirdTriple
  infer_instance

theorem thirdTriple_image (h : meetGraph ≃g meetGraph) (t u : Finset (Fin 27)) :
    ThirdTriple (t.image h) (u.image h) ↔ ThirdTriple t u := by
  unfold ThirdTriple
  rw [trihedralPairOf_image, ← Finset.image_union, ← Finset.image_sdiff _ _ h.injective,
    image_mem_skewTriples_iff, diagonalsOf_image]

/-- `ThirdTriple` with the membership in `skewTriples` unfolded, for the kernel. -/
def ThirdTripleExpanded (t u : Finset (Fin 27)) : Prop :=
  ((trihedralPairOf t \ (t ∪ u)).card = 3 ∧
    ∀ x ∈ trihedralPairOf t \ (t ∪ u), ∀ y ∈ trihedralPairOf t \ (t ∪ u), ¬ meetGraph.Adj x y) ∧
    DiagonalsOf (t ∪ u) (trihedralPairOf t \ (t ∪ u))

instance (t u : Finset (Fin 27)) : Decidable (ThirdTripleExpanded t u) := by
  unfold ThirdTripleExpanded
  infer_instance

theorem ThirdTripleExpanded.thirdTriple {t u : Finset (Fin 27)} (h : ThirdTripleExpanded t u) :
    ThirdTriple t u :=
  ⟨mem_skewTriples.2 h.1, h.2⟩

theorem thirdTriple_baseTriple : ∀ a ∈ levelSet 2 baseTriple, ∀ b ∈ levelSet 2 baseTriple, a < b →
    ∀ c ∈ levelSet 2 baseTriple, b < c →
    (∀ x ∈ ({a, b, c} : Finset (Fin 27)), ∀ y ∈ ({a, b, c} : Finset (Fin 27)),
      ¬ meetGraph.Adj x y) → ThirdTripleExpanded baseTriple {a, b, c} := by
  decide +kernel

/-- **Small hexagons.** Let `t`, `u` be disjoint skew triples such that every line of `t ∪ u`
meets exactly two lines of `t ∪ u`. Then `t ∪ u` lies in a unique trihedral pair, the trihedral
pair `X` of `t`; `X ∖ (t ∪ u)` is a skew triple, and its lines correspond to the three diagonals
of the hexagon `t ∪ u`. -/
theorem smallHexagon {t u : Finset (Fin 27)} (ht : t ∈ skewTriples) (hu : u ∈ skewTriples)
    (hd : Disjoint t u) (hh : ∀ x ∈ t ∪ u, ((t ∪ u).filter (meetGraph.Adj x)).card = 2) :
    trihedralPairs.filter (t ∪ u ⊆ ·) = {trihedralPairOf t} ∧
      trihedralPairOf t \ (t ∪ u) ∈ skewTriples ∧
      DiagonalsOf (t ∪ u) (trihedralPairOf t \ (t ∪ u)) := by
  have hsub : u ⊆ levelSet 2 t := fun x hx => by
    have h2 := hh x (Finset.mem_union_right _ hx)
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd)]
      at h2
    have h0 : u.filter (meetGraph.Adj x) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun y hy => (mem_skewTriples.1 hu).2 x hx y hy
    rw [h0, Finset.card_empty, add_zero] at h2
    exact mem_levelSet.2 ⟨Finset.disjoint_right.1 hd hx, h2⟩
  have hP : t ∪ u ⊆ trihedralPairOf t := Finset.union_subset_union (subset_refl t) hsub
  refine ⟨?_, ?_⟩
  · ext P
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hP', hs⟩
      exact (subset_trihedralPair_iff t ht P).1 ⟨hP', Finset.union_subset_left hs⟩
    · rintro rfl
      exact ⟨((subset_trihedralPair_iff t ht _).2 rfl).1, hP⟩
  · change ThirdTriple t u
    obtain ⟨h, rfl⟩ := exists_iso_skewTriple ht
    have hu' : u = (u.image h.symm).image h := (symm_image h u).symm
    rw [hu', thirdTriple_image]
    have hs' : u.image h.symm ⊆ levelSet 2 baseTriple := by
      rw [hu', levelSet_image, Finset.image_subset_image_iff h.injective] at hsub
      exact hsub
    have ht' : u.image h.symm ∈ skewTriples := image_mem_skewTriples h.symm hu
    obtain ⟨a, b, c, hab, hbc, e⟩ := exists_lt_of_card_eq_three (mem_skewTriples.1 ht').1
    have mem : ∀ x ∈ ({a, b, c} : Finset (Fin 27)), x ∈ levelSet 2 baseTriple :=
      fun x hx => hs' (e ▸ hx)
    rw [e] at ht' ⊢
    exact (thirdTriple_baseTriple a (mem a (by simp only [Finset.mem_insert, true_or]))
      b (mem b (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) hab
      c (mem c (by simp only [Finset.mem_insert, Finset.mem_singleton, or_true])) hbc
      (mem_skewTriples.1 ht').2).thirdTriple

end LeanPool.TwentySevenLines
