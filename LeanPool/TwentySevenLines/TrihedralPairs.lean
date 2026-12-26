/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.TwentySevenLines.Sixes

/-!
# Steiner trihedral pairs

A *Steiner trihedral pair* is a set of nine lines that can be arranged in a `3 × 3` array so that
two of them meet if and only if they lie in the same row or in the same column. The rows are then
three tritangent planes, and so are the columns: the nine lines are cut out by two trihedra.
Here the array is the graph `grid` on `Fin 9` (cell `3i + j` in row `i` and column `j`), the
rook's graph `K₃ □ K₃`.

## Main results

* `subset_trihedralPair_iff`: a skew triple lies in exactly one trihedral pair, formed of the
  triple and the six lines meeting exactly two of its lines;
* `card_trihedralPairs`: there are `120` trihedral pairs.

## Implementation notes

That the set `trihedralPairOf τ` is a trihedral pair is checked by the kernel on an explicit
labelling of the cells (`cellsOf`) for `τ = {a₀, a₁, a₂}`, and moved by automorphisms. The
number `120` comes by double counting against the `720` skew triples: a trihedral pair contains
six skew triples, the transversals of the array.
-/

@[expose] public section

namespace LeanPool.TwentySevenLines

/-! ## The `3 × 3` array -/

/-- Two cells `3i + j` of the `3 × 3` array share exactly one of the row and the column. -/
def gridAdj (u v : Fin 9) : Bool := (u.val / 3 == v.val / 3) != (u.val % 3 == v.val % 3)

/-- The rook's graph on the `3 × 3` array. -/
def grid : SimpleGraph (Fin 9) where
  Adj u v := gridAdj u v = true
  symm := ⟨fun u v h => ((by decide : ∀ u v : Fin 9, gridAdj u v = gridAdj v u) u v).symm.trans h⟩
  loopless := ⟨fun u h => by
    rw [(by decide : ∀ u : Fin 9, gridAdj u u = false) u] at h
    exact Bool.false_ne_true h⟩

instance : DecidableRel grid.Adj := fun u v => inferInstanceAs (Decidable (gridAdj u v = true))

/-- The transversals of the array: its independent `3`-sets. -/
def gridTransversals : Finset (Finset (Fin 9)) :=
  (Finset.univ.powersetCard 3).filter fun s => ∀ x ∈ s, ∀ y ∈ s, ¬ grid.Adj x y

theorem card_gridTransversals : gridTransversals.card = 6 := by
  decide

theorem grid_two : ∀ s ∈ gridTransversals, ∀ u, u ∉ s → (s.filter (grid.Adj u)).card = 2 := by
  decide +kernel

/-! ## Trihedral pairs -/

/-- Nine lines forming a Steiner trihedral pair: the image of an embedding of the array, two
lines meeting exactly when their cells share a row or a column. -/
def IsTrihedralPair (X : Finset (Fin 27)) : Prop :=
  ∃ e : Fin 9 ↪ Fin 27, (∀ u v, meetGraph.Adj (e u) (e v) ↔ grid.Adj u v) ∧
    Finset.univ.map e = X

/-- The Steiner trihedral pairs. -/
noncomputable def trihedralPairs : Finset (Finset (Fin 27)) := by
  classical exact (Finset.univ.powersetCard 9).filter IsTrihedralPair

theorem card_of_isTrihedralPair {X : Finset (Fin 27)} (h : IsTrihedralPair X) : X.card = 9 := by
  obtain ⟨e, -, rfl⟩ := h
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem mem_trihedralPairs {X : Finset (Fin 27)} : X ∈ trihedralPairs ↔ IsTrihedralPair X := by
  classical
  rw [trihedralPairs, Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨fun h => h.2, fun h => ⟨⟨Finset.subset_univ _, card_of_isTrihedralPair h⟩, h⟩⟩

/-- The trihedral pair of a skew triple: the triple and the six lines meeting exactly two of its
lines. -/
def trihedralPairOf (τ : Finset (Fin 27)) : Finset (Fin 27) := τ ∪ levelSet 2 τ

/-- The first element of `l` satisfying `q` (`0` if none). -/
def first (l : List (Fin 27)) (q : Fin 27 → Bool) : Fin 27 := (l.find? q).getD 0

/-- A labelling of the elements of `l` by the cells `3i + j` of the array: `p`, the first
element, is the cell `(0, 0)`; `r₁` (its first neighbour) and `r₂` (the third vertex of their
triangle) complete its row; `c₁, c₂` (the next neighbour and the third vertex of that triangle)
its column; the cell `(i, j)`, `i, j ≠ 0`, is the element other than `p` meeting `cᵢ` and `rⱼ`. -/
def gridCells (l : List (Fin 27)) : List (Fin 27) :=
  let p := l.headD 0
  let r₁ := first l fun z => meetB p z
  let r₂ := first l fun z => meetB p z && meetB r₁ z
  let c₁ := first l fun z => meetB p z && z != r₁ && z != r₂
  let c₂ := first l fun z => meetB p z && meetB c₁ z
  let row := [p, r₁, r₂]
  let col := [p, c₁, c₂]
  (List.finRange 9).map fun k =>
    if k.val / 3 = 0 then row.getD (k.val % 3) 0
    else if k.val % 3 = 0 then col.getD (k.val / 3) 0
    else first l fun z =>
      z != p && meetB (col.getD (k.val / 3) 0) z && meetB (row.getD (k.val % 3) 0) z

/-- The cells of the array read off a set of nine lines. -/
def cellsOf (X : Finset (Fin 27)) (k : Fin 9) : Fin 27 :=
  (gridCells ((List.finRange 27).filter fun x => decide (x ∈ X))).getD k 0

/-- A finite check that `cellsOf X` arranges `X` as a trihedral pair. -/
def GridCheck (X : Finset (Fin 27)) : Prop :=
  (∀ u v : Fin 9, cellsOf X u = cellsOf X v → u = v) ∧
    (∀ u v : Fin 9, meetB (cellsOf X u) (cellsOf X v) = gridAdj u v) ∧
    Finset.univ.image (cellsOf X) = X

instance : DecidablePred GridCheck := fun X => by unfold GridCheck; infer_instance

theorem isTrihedralPair_of_check {X : Finset (Fin 27)} (h : GridCheck X) :
    IsTrihedralPair X := by
  obtain ⟨hi, ha, hx⟩ := h
  refine ⟨⟨cellsOf X, fun u v huv => hi u v huv⟩, fun u v => ?_, ?_⟩
  · change meetGraph.Adj (cellsOf X u) (cellsOf X v) ↔ _
    rw [adj_iff, ha u v]
    rfl
  · rw [Finset.map_eq_image]
    exact hx

theorem check_trihedralPairOf_baseTriple : GridCheck (trihedralPairOf baseTriple) := by
  decide +kernel

theorem image_isTrihedralPair (h : meetGraph ≃g meetGraph) {X : Finset (Fin 27)}
    (hX : IsTrihedralPair X) : IsTrihedralPair (X.image h) := by
  obtain ⟨e, hadj, rfl⟩ := hX
  refine ⟨e.trans h.toEquiv.toEmbedding, fun u v => ?_, ?_⟩
  · change meetGraph.Adj (h (e u)) (h (e v)) ↔ _
    rw [h.map_adj_iff]
    exact hadj u v
  · rw [Finset.map_eq_image, Finset.map_eq_image, Finset.image_image]
    rfl

theorem trihedralPairOf_image (h : meetGraph ≃g meetGraph) (τ : Finset (Fin 27)) :
    trihedralPairOf (τ.image h) = (trihedralPairOf τ).image h := by
  rw [trihedralPairOf, trihedralPairOf, Finset.image_union, levelSet_image]

theorem isTrihedralPair_trihedralPairOf {τ : Finset (Fin 27)} (hτ : τ ∈ skewTriples) :
    IsTrihedralPair (trihedralPairOf τ) := by
  obtain ⟨h, rfl⟩ := exists_iso_skewTriple hτ
  rw [trihedralPairOf_image]
  exact image_isTrihedralPair h (isTrihedralPair_of_check check_trihedralPairOf_baseTriple)

/-- The skew triples contained in a trihedral pair are the images of the transversals. -/
theorem skewTriples_in_trihedralPair (e : Fin 9 ↪ Fin 27)
    (hadj : ∀ u v, meetGraph.Adj (e u) (e v) ↔ grid.Adj u v) :
    skewTriples.filter (· ⊆ Finset.univ.map e) = gridTransversals.image (Finset.map e) := by
  ext τ
  rw [Finset.mem_filter, Finset.mem_image, mem_skewTriples]
  constructor
  · rintro ⟨⟨h3, hd⟩, hsub⟩
    obtain ⟨u, -, rfl⟩ := Finset.subset_map_iff.1 hsub
    refine ⟨u, Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩, ?_⟩,
      rfl⟩
    · rwa [Finset.card_map] at h3
    · exact fun x hx y hy hxy => hd (e x) (Finset.mem_map_of_mem e hx) (e y)
        (Finset.mem_map_of_mem e hy) ((hadj x y).2 hxy)
  · rintro ⟨u, hu, rfl⟩
    rw [gridTransversals, Finset.mem_filter, Finset.mem_powersetCard] at hu
    refine ⟨⟨by rw [Finset.card_map]; exact hu.1.2, ?_⟩,
      Finset.map_subset_map.2 (Finset.subset_univ _)⟩
    intro x hx y hy hxy
    rw [Finset.mem_map] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact hu.2 a ha b hb ((hadj a b).1 hxy)

theorem trihedralPair_eq {X τ : Finset (Fin 27)} (hX : IsTrihedralPair X)
    (hτ : τ ∈ skewTriples) (hτX : τ ⊆ X) : X = trihedralPairOf τ := by
  have h9 := card_of_isTrihedralPair (isTrihedralPair_trihedralPairOf hτ)
  obtain ⟨e, hadj, rfl⟩ := hX
  have hm : τ ∈ skewTriples.filter (· ⊆ Finset.univ.map e) := Finset.mem_filter.2 ⟨hτ, hτX⟩
  rw [skewTriples_in_trihedralPair e hadj, Finset.mem_image] at hm
  obtain ⟨s, hs, rfl⟩ := hm
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · rw [Finset.mem_map] at hx
    obtain ⟨u, -, rfl⟩ := hx
    by_cases hu : u ∈ s
    · exact Finset.mem_union_left _ (Finset.mem_map_of_mem e hu)
    · refine Finset.mem_union_right _ (mem_levelSet.2
        ⟨fun h => hu ((Finset.mem_map' e).1 h), ?_⟩)
      rw [Finset.filter_map, Finset.card_map]
      exact (congrArg Finset.card (Finset.filter_congr fun v _ => hadj u v)).trans
        (grid_two s hs u hu)
  · rw [h9, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- **A skew triple lies in exactly one trihedral pair**, formed of the triple and of the six
lines meeting exactly two of its lines. -/
theorem subset_trihedralPair_iff : ∀ τ ∈ skewTriples, ∀ X,
    X ∈ trihedralPairs ∧ τ ⊆ X ↔ X = trihedralPairOf τ := by
  intro τ hτ X
  constructor
  · exact fun h => trihedralPair_eq (mem_trihedralPairs.1 h.1) hτ h.2
  · rintro rfl
    exact ⟨mem_trihedralPairs.2 (isTrihedralPair_trihedralPairOf hτ), Finset.subset_union_left⟩

/-- **There are `120` Steiner trihedral pairs.** -/
theorem card_trihedralPairs : trihedralPairs.card = 120 := by
  have h := Finset.card_mul_eq_card_mul (s := trihedralPairs) (t := skewTriples)
    (r := fun X τ => τ ⊆ X) (m := 6) (n := 1) (fun X hX => ?_) (fun τ hτ => ?_)
  · rw [card_skewTriples] at h
    omega
  · obtain ⟨e, hadj, rfl⟩ := mem_trihedralPairs.1 hX
    change (skewTriples.filter (· ⊆ Finset.univ.map e)).card = 6
    rw [skewTriples_in_trihedralPair e hadj,
      Finset.card_image_of_injective _ (Finset.map_injective e), card_gridTransversals]
  · change (trihedralPairs.filter (τ ⊆ ·)).card = 1
    exact Finset.card_eq_one.2 ⟨trihedralPairOf τ, Finset.ext fun X => by
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact subset_trihedralPair_iff τ hτ X⟩

end LeanPool.TwentySevenLines
