/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.TwentySevenLines.RelativePositions

/-!
# Squares and anti-squares in a trihedral pair

A *square* is a set of four lines each meeting exactly two of the others (an induced `4`-cycle of
the intersection graph), an *anti-square* a set of four lines each meeting exactly one of the
others. In a trihedral pair `X`, seen as a `3 × 3` array in which two lines meet when they lie in
one row or one column, these are the following configurations.

## Main results

* `isSquare_iff`: the squares contained in `X` are the sets `X ∖ star X a`, `a ∈ X` (two rows
  and two columns); `centre_of_square`: `a`, the *centre* of the square, is the only line of `X`
  outside it skew to all its lines;
* `shadow_is_side`, `adj_iff_opposite_sides`: each line of `star X a ∖ {a}` meets exactly two
  lines of the square of centre `a`, forming a side of it, and two such lines meet if and only if
  their sides are opposite;
* `isAntiSquare_iff`: the anti-squares contained in `X` are the sets `star X a ∖ {a}`;
* `card_trihedralPairs_containing_antiSquare`, `card_trihedralPairs_containing_square`: an
  anti-square of a trihedral pair lies in exactly four trihedral pairs, a square in only one;
* `card_third_skew`: two skew lines of `X` lie in exactly one skew triple contained in `X`.
-/

@[expose] public section

namespace LeanPool.TwentySevenLines

/-- `S` is a square: four lines, each meeting exactly two of the others (an induced
`4`-cycle of the intersection graph). -/
def IsSquare (S : Finset (Fin 27)) : Prop :=
  S.card = 4 ∧ ∀ x ∈ S, (S.filter (meetGraph.Adj x)).card = 2

instance : DecidablePred IsSquare := fun _ => inferInstanceAs (Decidable (_ ∧ _))

theorem filter_adj_image (h : meetGraph ≃g meetGraph) (S : Finset (Fin 27)) (y : Fin 27) :
    (S.image h).filter (meetGraph.Adj (h y)) = (S.filter (meetGraph.Adj y)).image h := by
  rw [Finset.filter_image]
  exact congrArg (Finset.image h) (Finset.filter_congr fun _ _ => h.map_adj_iff)

theorem isSquare_image (h : meetGraph ≃g meetGraph) (S : Finset (Fin 27)) :
    IsSquare (S.image h) ↔ IsSquare S := by
  rw [IsSquare, IsSquare, Finset.card_image_of_injective _ h.injective, Finset.forall_mem_image]
  simp only [filter_adj_image, Finset.card_image_of_injective _ h.injective]

/-- The square of centre `a` in `X`: the lines of `X` outside the star of `a`. -/
def squareOf (X : Finset (Fin 27)) (a : Fin 27) : Finset (Fin 27) := X \ star X a

/-- The anti-square of `a` in `X`: the star of `a` without `a`. -/
def antiSquareOf (X : Finset (Fin 27)) (a : Fin 27) : Finset (Fin 27) := (star X a).erase a

theorem squareOf_image (h : meetGraph ≃g meetGraph) (X : Finset (Fin 27)) (a : Fin 27) :
    squareOf (X.image h) (h a) = (squareOf X a).image h := by
  rw [squareOf, squareOf, star_image, Finset.image_sdiff _ _ h.injective]

theorem antiSquareOf_image (h : meetGraph ≃g meetGraph) (X : Finset (Fin 27)) (a : Fin 27) :
    antiSquareOf (X.image h) (h a) = (antiSquareOf X a).image h := by
  rw [antiSquareOf, antiSquareOf, star_image, Finset.image_erase h.injective]

/-- A property of the sets of four lines of `pair₀`, checked on increasing quadruples. -/
theorem of_subset_pair₀ (P : Finset (Fin 27) → Prop) {S : Finset (Fin 27)} (hS : S ⊆ pair₀)
    (h4 : S.card = 4) (hP : ∀ p ∈ pair₀, ∀ q ∈ pair₀, p < q → ∀ r ∈ pair₀, q < r →
      ∀ s ∈ pair₀, r < s → P {p, q, r, s}) : P S := by
  obtain ⟨p, q, r, s, hpq, hqr, hrs, rfl⟩ := exists_lt_of_card_eq_four h4
  have m : ∀ x, x ∈ ({p, q, r, s} : Finset (Fin 27)) → x ∈ pair₀ := fun x hx => hS hx
  exact hP p (m p (by simp only [Finset.mem_insert, true_or])) q
    (m q (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) hpq r
    (m r (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) hqr s
    (m s (by simp only [Finset.mem_insert, Finset.mem_singleton, or_true])) hrs

theorem isSquare_pair₀ : ∀ p ∈ pair₀, ∀ q ∈ pair₀, p < q → ∀ r ∈ pair₀, q < r →
    ∀ s ∈ pair₀, r < s → IsSquare {p, q, r, s} → ∃ a ∈ pair₀, {p, q, r, s} = squareOf pair₀ a := by
  decide +kernel

theorem regular_squareOf_pair₀ : ∀ a ∈ pair₀, ∀ x ∈ squareOf pair₀ a,
    ((squareOf pair₀ a).filter (meetGraph.Adj x)).card = 2 := by
  decide +kernel

theorem card_squareOf_pair₀ : ∀ a ∈ pair₀, (squareOf pair₀ a).card = 4 := by
  decide +kernel

theorem isSquare_pair₀_iff {S : Finset (Fin 27)} (hS : S ⊆ pair₀) :
    IsSquare S ↔ ∃ a ∈ pair₀, S = squareOf pair₀ a := by
  refine ⟨fun h => of_subset_pair₀ (fun S => IsSquare S → ∃ a ∈ pair₀, S = squareOf pair₀ a) hS
    h.1 isSquare_pair₀ h, ?_⟩
  rintro ⟨a, ha, rfl⟩
  exact ⟨card_squareOf_pair₀ a ha, regular_squareOf_pair₀ a ha⟩

theorem centre_pair₀ : ∀ a ∈ pair₀,
    pair₀.filter (fun b => b ∉ squareOf pair₀ a ∧ ∀ y ∈ squareOf pair₀ a, ¬ meetGraph.Adj b y) =
      {a} := by
  decide +kernel

theorem skewTriple_pair₀ : ∀ x ∈ pair₀, ∀ y ∈ pair₀, x ≠ y → ¬ meetGraph.Adj x y →
    (pair₀.filter fun z => z ≠ x ∧ z ≠ y ∧ ¬ meetGraph.Adj x z ∧ ¬ meetGraph.Adj y z).card =
      1 := by
  decide +kernel

theorem side_pair₀ : ∀ a ∈ pair₀, ∀ y ∈ antiSquareOf pair₀ a, meetGraph.Adj a y ∧
    ((squareOf pair₀ a).filter (meetGraph.Adj y)).card = 2 ∧
    ∀ u ∈ (squareOf pair₀ a).filter (meetGraph.Adj y),
      ∀ v ∈ (squareOf pair₀ a).filter (meetGraph.Adj y), u ≠ v → meetGraph.Adj u v := by
  decide +kernel

theorem opposite_sides_pair₀ : ∀ a ∈ pair₀, ∀ y ∈ antiSquareOf pair₀ a,
    ∀ y' ∈ antiSquareOf pair₀ a, y ≠ y' → (meetGraph.Adj y y' ↔
      Disjoint ((squareOf pair₀ a).filter (meetGraph.Adj y))
        ((squareOf pair₀ a).filter (meetGraph.Adj y'))) := by
  decide +kernel

/-- **The squares of a trihedral pair.** The squares contained in a trihedral pair `X` are the
sets `X ∖ star X a`, `a ∈ X`: two rows and two columns of the array. -/
theorem isSquare_iff {X : Finset (Fin 27)} (hX : X ∈ trihedralPairs) {S : Finset (Fin 27)}
    (hS : S ⊆ X) : IsSquare S ↔ ∃ a ∈ X, S = squareOf X a := by
  obtain ⟨h, rfl⟩ := exists_iso_trihedralPair hX
  have hS' : S = (S.image h.symm).image h := (symm_image h S).symm
  have hsub : S.image h.symm ⊆ pair₀ := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (hS hy)
    rwa [h.symm_apply_apply]
  rw [hS', isSquare_image, isSquare_pair₀_iff hsub]
  constructor
  · rintro ⟨a, ha, e⟩
    exact ⟨h a, Finset.mem_image_of_mem _ ha, by rw [e, squareOf_image]⟩
  · rintro ⟨b, hb, e⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    rw [squareOf_image] at e
    exact ⟨a, ha, Finset.image_injective h.injective e⟩

/-- The centre of the square `X ∖ star X a` is `a`: the only line of `X` outside the square
meeting none of its lines. -/
theorem centre_of_square {X : Finset (Fin 27)} (hX : X ∈ trihedralPairs) {a : Fin 27}
    (ha : a ∈ X) :
    X.filter (fun b => b ∉ squareOf X a ∧ ∀ y ∈ squareOf X a, ¬ meetGraph.Adj b y) = {a} := by
  obtain ⟨h, rfl⟩ := exists_iso_trihedralPair hX
  obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
  rw [squareOf_image, Finset.filter_image, ← Finset.image_singleton, ← centre_pair₀ a ha']
  refine congrArg (Finset.image h) (Finset.filter_congr fun b _ => ?_)
  rw [h.injective.mem_finset_image, Finset.forall_mem_image]
  simp only [h.map_adj_iff]

/-- Two skew lines `x`, `y` of a trihedral pair `X` lie in a unique skew triple contained in
`X`: exactly one line of `X` is skew to both. -/
theorem card_third_skew {X : Finset (Fin 27)} (hX : X ∈ trihedralPairs) {x y : Fin 27}
    (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) (hn : ¬ meetGraph.Adj x y) :
    (X.filter fun z => z ≠ x ∧ z ≠ y ∧ ¬ meetGraph.Adj x z ∧ ¬ meetGraph.Adj y z).card = 1 := by
  obtain ⟨h, rfl⟩ := exists_iso_trihedralPair hX
  obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
  rw [Finset.filter_image, Finset.card_image_of_injective _ h.injective,
    ← skewTriple_pair₀ x hx' y hy' (fun e => hxy (congrArg h e))
      fun e => hn (h.map_adj_iff.2 e)]
  refine congrArg Finset.card (Finset.filter_congr fun z _ => ?_)
  simp only [h.injective.ne_iff, h.map_adj_iff]

/-- Let `X ∖ star X a` be the square of centre `a`. Each of the four lines `y` of
`star X a ∖ {a}` meets `a` and exactly two lines of the square, which meet each other: the
shadow of `y` on the square is a side of the square. -/
theorem shadow_is_side {X : Finset (Fin 27)} (hX : X ∈ trihedralPairs) {a : Fin 27}
    (ha : a ∈ X) : ∀ y ∈ antiSquareOf X a, meetGraph.Adj a y ∧
      ((squareOf X a).filter (meetGraph.Adj y)).card = 2 ∧
      ∀ u ∈ (squareOf X a).filter (meetGraph.Adj y),
        ∀ v ∈ (squareOf X a).filter (meetGraph.Adj y), u ≠ v → meetGraph.Adj u v := by
  obtain ⟨h, rfl⟩ := exists_iso_trihedralPair hX
  obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
  rw [antiSquareOf_image, squareOf_image]
  simp only [Finset.forall_mem_image, filter_adj_image,
    Finset.card_image_of_injective _ h.injective, h.map_adj_iff, h.injective.ne_iff]
  exact side_pair₀ a ha'

/-- Two lines of `star X a ∖ {a}` meet if and only if their shadows are opposite (disjoint)
sides of the square `X ∖ star X a`. -/
theorem adj_iff_opposite_sides {X : Finset (Fin 27)} (hX : X ∈ trihedralPairs) {a : Fin 27}
    (ha : a ∈ X) :
    ∀ y ∈ antiSquareOf X a, ∀ y' ∈ antiSquareOf X a, y ≠ y' →
      (meetGraph.Adj y y' ↔
        Disjoint ((squareOf X a).filter (meetGraph.Adj y))
          ((squareOf X a).filter (meetGraph.Adj y'))) := by
  obtain ⟨h, rfl⟩ := exists_iso_trihedralPair hX
  obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
  rw [antiSquareOf_image, squareOf_image]
  simp only [Finset.forall_mem_image, filter_adj_image, Finset.disjoint_image h.injective,
    h.map_adj_iff, h.injective.ne_iff]
  exact opposite_sides_pair₀ a ha'

/-! ## Anti-squares -/

/-- `S` is an anti-square: four lines, each meeting exactly one of the others (two disjoint
edges of the intersection graph). -/
def IsAntiSquare (S : Finset (Fin 27)) : Prop :=
  S.card = 4 ∧ ∀ x ∈ S, (S.filter (meetGraph.Adj x)).card = 1

instance : DecidablePred IsAntiSquare := fun _ => inferInstanceAs (Decidable (_ ∧ _))

theorem isAntiSquare_image (h : meetGraph ≃g meetGraph) (S : Finset (Fin 27)) :
    IsAntiSquare (S.image h) ↔ IsAntiSquare S := by
  rw [IsAntiSquare, IsAntiSquare, Finset.card_image_of_injective _ h.injective,
    Finset.forall_mem_image]
  simp only [filter_adj_image, Finset.card_image_of_injective _ h.injective]

theorem isAntiSquare_pair₀ : ∀ p ∈ pair₀, ∀ q ∈ pair₀, p < q → ∀ r ∈ pair₀, q < r →
    ∀ s ∈ pair₀, r < s → IsAntiSquare {p, q, r, s} →
      ∃ a ∈ pair₀, {p, q, r, s} = antiSquareOf pair₀ a := by
  decide +kernel

theorem isAntiSquare_antiSquareOf_pair₀ :
    ∀ a ∈ pair₀, IsAntiSquare (antiSquareOf pair₀ a) := by
  decide +kernel

theorem isAntiSquare_pair₀_iff {S : Finset (Fin 27)} (hS : S ⊆ pair₀) :
    IsAntiSquare S ↔ ∃ a ∈ pair₀, S = antiSquareOf pair₀ a := by
  refine ⟨fun h => of_subset_pair₀
    (fun S => IsAntiSquare S → ∃ a ∈ pair₀, S = antiSquareOf pair₀ a) hS h.1 isAntiSquare_pair₀ h,
    ?_⟩
  rintro ⟨a, ha, rfl⟩
  exact isAntiSquare_antiSquareOf_pair₀ a ha

/-- **The anti-squares of a trihedral pair.** The anti-squares contained in a trihedral pair
`X` are the sets `star X a ∖ {a}`, `a ∈ X`; with `isSquare_iff`, the map
`S ↦ X ∖ (S ∪ {centre})` is a bijection from the squares of `X` onto its anti-squares. -/
theorem isAntiSquare_iff {X : Finset (Fin 27)} (hX : X ∈ trihedralPairs) {S : Finset (Fin 27)}
    (hS : S ⊆ X) : IsAntiSquare S ↔ ∃ a ∈ X, S = antiSquareOf X a := by
  obtain ⟨h, rfl⟩ := exists_iso_trihedralPair hX
  have hS' : S = (S.image h.symm).image h := (symm_image h S).symm
  have hsub : S.image h.symm ⊆ pair₀ := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (hS hy)
    rwa [h.symm_apply_apply]
  rw [hS', isAntiSquare_image, isAntiSquare_pair₀_iff hsub]
  constructor
  · rintro ⟨a, ha, e⟩
    exact ⟨h a, Finset.mem_image_of_mem _ ha, by rw [e, antiSquareOf_image]⟩
  · rintro ⟨b, hb, e⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    rw [antiSquareOf_image] at e
    exact ⟨a, ha, Finset.image_injective h.injective e⟩

theorem four_pair₀ : ∀ a ∈ pair₀,
    (Finset.univ.filter fun i => antiSquareOf pair₀ a ⊆ listedPair i).card = 4 := by
  decide +kernel

theorem one_pair₀ :
    ∀ a ∈ pair₀, (Finset.univ.filter fun i => squareOf pair₀ a ⊆ listedPair i).card = 1 := by
  decide +kernel

theorem image_subset_image_iff_of_iso (h : meetGraph ≃g meetGraph) (S Y : Finset (Fin 27)) :
    S.image h ⊆ Y.image h ↔ S ⊆ Y :=
  Finset.image_subset_image_iff h.injective

/-- An anti-square of a trihedral pair lies in exactly four trihedral pairs. -/
theorem card_trihedralPairs_containing_antiSquare {X : Finset (Fin 27)}
    (hX : X ∈ trihedralPairs) {a : Fin 27} (ha : a ∈ X) :
    (trihedralPairs.filter (antiSquareOf X a ⊆ ·)).card = 4 := by
  obtain ⟨h, rfl⟩ := exists_iso_trihedralPair hX
  obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
  rw [antiSquareOf_image, card_transport h _ ((antiSquareOf pair₀ a) ⊆ ·)
      fun Y => image_subset_image_iff_of_iso h _ Y,
    card_filter_trihedralPairs]
  exact four_pair₀ a ha'

/-- A square of a trihedral pair lies in no other trihedral pair. -/
theorem card_trihedralPairs_containing_square {X : Finset (Fin 27)}
    (hX : X ∈ trihedralPairs) {a : Fin 27} (ha : a ∈ X) :
    (trihedralPairs.filter (squareOf X a ⊆ ·)).card = 1 := by
  obtain ⟨h, rfl⟩ := exists_iso_trihedralPair hX
  obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
  rw [squareOf_image, card_transport h _ ((squareOf pair₀ a) ⊆ ·)
      fun Y => image_subset_image_iff_of_iso h _ Y,
    card_filter_trihedralPairs]
  exact one_pair₀ a ha'

end LeanPool.TwentySevenLines
