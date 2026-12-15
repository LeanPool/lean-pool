/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.Counting
public import Mathlib.Data.Sym.Sym2

/-!
The definition of "rare" in terms of unordered pairs.

`Defs.lean` counts ordered pairs (`pairsAt`), so that "at most `n` unordered pairs" reads
`#(pairsAt A d) ≤ 2 * n`. This file introduces the set of unordered pairs at distance `d`,
shows that it has exactly half as many elements, and restates `IsRare` in terms of
unordered pairs: realised by at least one and at most `n` of them.
-/

@[expose] public section

open Finset

namespace RareDistances

variable {α : Type*} [MetricSpace α]

open scoped Classical in
/-- The unordered pairs `{x, y}` of distinct points of `A` at distance `d`. -/
noncomputable def unorderedPairsAt (A : Finset α) (d : ℝ) : Finset (Sym2 α) :=
  (pairsAt A d).image fun e => s(e.1, e.2)

open scoped Classical in
theorem mem_unorderedPairsAt {A : Finset α} {d : ℝ} {z : Sym2 α} :
    z ∈ unorderedPairsAt A d ↔ ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ dist x y = d ∧ z = s(x, y) := by
  unfold unorderedPairsAt
  rw [mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨h1, h2, hne, hd⟩ := mem_pairsAt.1 he
    exact ⟨e.1, h1, e.2, h2, hne, hd, rfl⟩
  · rintro ⟨x, hx, y, hy, hne, hd, rfl⟩
    exact ⟨(x, y), mem_pairsAt.2 ⟨hx, hy, hne, hd⟩, rfl⟩

open scoped Classical in
/-- Each unordered pair corresponds to exactly two ordered pairs. -/
theorem card_pairsAt_eq_two_mul (A : Finset α) (d : ℝ) :
    #(pairsAt A d) = 2 * #(unorderedPairsAt A d) := by
  unfold unorderedPairsAt
  have hmaps : ((pairsAt A d : Finset (α × α)) : Set (α × α)).MapsTo
      (fun e => s(e.1, e.2)) ((pairsAt A d).image fun e => s(e.1, e.2)) :=
    fun e he => mem_coe.2 (mem_image_of_mem _ (mem_coe.1 he))
  rw [card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ z ∈ (pairsAt A d).image (fun e : α × α => s(e.1, e.2)),
      #((pairsAt A d).filter fun e => s(e.1, e.2) = z) = 2 := by
    intro z hz
    obtain ⟨e, he, rfl⟩ := mem_image.1 hz
    obtain ⟨h1, h2, hne, hd⟩ := mem_pairsAt.1 he
    have : (pairsAt A d).filter (fun e' => s(e'.1, e'.2) = s(e.1, e.2)) =
        {(e.1, e.2), (e.2, e.1)} := by
      ext e'
      simp only [mem_filter, mem_insert, mem_singleton, Sym2.eq_iff]
      constructor
      · rintro ⟨-, h | h⟩
        · exact Or.inl (Prod.ext h.1 h.2)
        · exact Or.inr (Prod.ext h.1 h.2)
      · rintro (h | h)
        · rw [h]
          exact ⟨mem_pairsAt.2 ⟨h1, h2, hne, hd⟩, Or.inl ⟨rfl, rfl⟩⟩
        · rw [h]
          refine ⟨mem_pairsAt.2 ⟨h2, h1, hne.symm, ?_⟩, Or.inr ⟨rfl, rfl⟩⟩
          rw [dist_comm]
          exact hd
    rw [this]
    exact card_pair fun h => hne (congrArg Prod.fst h)
  rw [sum_congr rfl hfib]
  simp [mul_comm]

open scoped Classical in
/-- A distance is rare iff it is realised by at least one and at most `#A` unordered pairs
of points of `A`. -/
theorem isRare_iff_unordered (A : Finset α) (d : ℝ) :
    IsRare A d ↔ 0 < #(unorderedPairsAt A d) ∧ #(unorderedPairsAt A d) ≤ #A := by
  unfold IsRare
  rw [card_pairsAt_eq_two_mul]
  constructor
  · rintro ⟨hd, hle⟩
    obtain ⟨x, hx, y, hy, hne, hdist⟩ := mem_distSet.1 hd
    refine ⟨card_pos.2 ⟨s(x, y), mem_unorderedPairsAt.2 ⟨x, hx, y, hy, hne, hdist, rfl⟩⟩, ?_⟩
    omega
  · rintro ⟨hpos, hle⟩
    obtain ⟨z, hz⟩ := card_pos.1 hpos
    obtain ⟨x, hx, y, hy, hne, hdist, -⟩ := mem_unorderedPairsAt.1 hz
    exact ⟨mem_distSet.2 ⟨x, hx, y, hy, hne, hdist⟩, by omega⟩

open scoped Classical in
/-- `R(A)` is the number of distances realised by at least one and at most `#A` unordered
pairs. -/
theorem rareCount_eq (A : Finset α) :
    rareCount A = #((distSet A).filter fun d => #(unorderedPairsAt A d) ≤ #A) := by
  unfold rareCount rareSet
  congr 1
  refine filter_congr fun d _ => ?_
  rw [card_pairsAt_eq_two_mul]
  omega

end RareDistances
