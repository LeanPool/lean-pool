/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilyOccurrenceStep

/-! # A passive marked occurrence alongside an active turn family -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Proof invariant for a passive observer. All data are parameters. Only
the active family is turned; this observer needs lower reserves, order and
separation, but no upper length bound. Its initialization and preservation
must be proved, rather than supplied as new hypotheses of the main theorem. -/
structure RankTurnObserverHypotheses {ι : Type*} [LinearOrder ι]
    (m n r : ℕ) (E : ι → ι → Prop) [DecidableRel E] (S : Finset ι)
    (d : ℕ) (core : List (Fin m × Bool)) (coreRoot : FreeGroup (Fin m))
    (A : FreeGroup (Fin m))
    (activeOcc : ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (j : ι) (observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (root : FreeGroup (Fin m)) (left right : List (Fin m × Bool)) : Prop where
  inactive : j ∉ S
  maximal : IsMaximalRankOccurrence n r A observer.1 observer.2.1 observer.2.2
  relator : root ^ n ∈ relators n r
  fractional : ∃ K : ℕ, observer.2.1 <+: (List.replicate K root.toWord).flatten
  period_length : root.toWord.length = d
  core_relator : coreRoot ^ n ∈ relators n r
  core_period_length : coreRoot.toWord.length = d
  core_fractional : ∃ K : ℕ, core <+: (List.replicate K coreRoot.toWord).flatten
  core_long : 16 * d ≤ core.length
  core_decomposition : observer.2.1 = left ++ core ++ right
  lower : (16 + 31 * (S.filter (E j)).card) * d ≤ observer.2.1.length
  order_left : ∀ i ∈ S, i < j → (activeOcc i).1.length < observer.1.length
  order_right : ∀ i ∈ S, j < i → observer.1.length < (activeOcc i).1.length
  separated_left : ∀ i ∈ S, i < j → ¬E i j → IsRankIsolatedToRight n r A (activeOcc i) observer
  separated_right : ∀ i ∈ S, j < i → ¬E i j → IsRankIsolatedToRight n r A observer (activeOcc i)
  reserve_left : ∀ i ∈ S, E i j → i < j → 31 * d ≤ left.length
  reserve_right : ∀ i ∈ S, E i j → j < i → 31 * d ≤ right.length

/-- Deleting one interacting active label pays for a strict thirty-one-period
loss of the passive side. This argument does not use an observer upper bound. -/
theorem observer_lower_after_interacting_step {ι : Type*} [DecidableEq ι]
    (E : ι → ι → Prop) [DecidableRel E] (S : Finset ι) (i j : ι) (d old new : ℕ)
    (hi : i ∈ S) (hji : E j i)
    (hlower : (16 + 31 * (S.filter (E j)).card) * d ≤ old)
    (hchange : old < new + 31 * d) :
    (16 + 31 * ((S.erase i).filter (E j)).card) * d ≤ new := by
  have hmem : i ∈ S.filter (E j) := Finset.mem_filter.mpr ⟨hi, hji⟩
  have hpos : 0 < (S.filter (E j)).card := Finset.card_pos.mpr ⟨i, hmem⟩
  rw [Finset.filter_erase, Finset.card_erase_of_mem hmem]
  have hsplit : (16 + 31 * (S.filter (E j)).card) * d =
      (16 + 31 * ((S.filter (E j)).card - 1)) * d + 31 * d := by
    rw [← Nat.add_mul]
    congr 1
    omega
  rw [hsplit] at hlower
  omega

end BurnsideX.Proof
