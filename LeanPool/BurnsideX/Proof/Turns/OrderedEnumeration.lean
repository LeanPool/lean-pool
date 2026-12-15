/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FiniteOccurrences
public import Mathlib.Data.Finset.Sort

/-! # Enumerating the actual finite occurrence family by increasing position -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A finite family with injective natural positions admits an increasing
enumeration. Use mathlib's ordered enumeration of its finite position image,
then recover the unique member at each position. -/
theorem exists_ordered_finite_enumeration {α : Type*} (S : Set α) (hfinite : S.Finite)
    (position : α → ℕ) (hinj : Set.InjOn position S) :
    ∃ N : ℕ, ∃ enumeration : Fin N → α,
      (∀ i, enumeration i ∈ S) ∧ StrictMono (fun i => position (enumeration i)) ∧
      Set.range enumeration = S := by
  classical
  let positions := (hfinite.image position).toFinset
  let e := positions.orderEmbOfFin rfl
  have hpoint : ∀ i : Fin positions.card, ∃ x ∈ S, position x = e i := by
    intro i
    have hmem : e i ∈ positions := Finset.orderEmbOfFin_mem positions rfl i
    have himage : e i ∈ position '' S := by
      simpa only [positions, Set.Finite.mem_toFinset] using hmem
    exact himage
  choose enumeration hmem hposition using hpoint
  refine ⟨positions.card, enumeration, hmem, ?_, ?_⟩
  · intro i j hij
    change position (enumeration i) < position (enumeration j)
    rw [hposition, hposition]
    exact e.strictMono hij
  · apply Set.Subset.antisymm
    · rintro _ ⟨i, rfl⟩
      exact hmem i
    · intro x hx
      have hpos : position x ∈ (positions : Set ℕ) := by
        exact (Set.Finite.mem_toFinset (hfinite.image position)).mpr ⟨x, hx, rfl⟩
      have hrange : Set.range e = (positions : Set ℕ) := Finset.range_orderEmbOfFin positions rfl
      obtain ⟨i, hi⟩ := hrange.symm ▸ hpos
      exact ⟨i, hinj (hmem i) hx ((hposition i).trans hi)⟩

/-- Any selected maximal occurrences have an increasing complete
enumeration. Start-position injectivity and finiteness were proved from the
literal occurrence API, so no ordering or enumeration is assumed. -/
theorem exists_ordered_maximal_rank_enumeration {m : ℕ} (n r : ℕ) (A : FreeGroup (Fin m))
    (S : Set (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)))
    (hS : ∀ t ∈ S, IsMaximalRankOccurrence n r A t.1 t.2.1 t.2.2) :
    ∃ N : ℕ, ∃ occ : Fin N → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
      (∀ i, occ i ∈ S) ∧ StrictMono (fun i => (occ i).1.length) ∧ Set.range occ = S := by
  apply exists_ordered_finite_enumeration S ((finite_maximalRankOccurrences n r A).subset hS)
    (fun t => t.1.length)
  intro x hx y hy hxy
  exact maximalRankOccurrence_start_injOn n r A (hS x hx) (hS y hy) hxy

end BurnsideX.Proof
