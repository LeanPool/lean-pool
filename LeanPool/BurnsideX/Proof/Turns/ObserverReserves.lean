/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ObserverInterface
public import LeanPool.BurnsideX.ART.Turns.CoverGraph

/-! # Passive marked reserves survive removal of one interacting label -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- In the consecutive-label graph, turning an active label either preserves
the observer's reserve on that side or removes its only neighbour on that side.
Thus every reserve still required after the step is present. -/
theorem observer_reserves_after_turn {ι : Type*} [LinearOrder ι]
    {m n r : ℕ} {E : ι → ι → Prop} [DecidableRel E]
    (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i)
    {S : Finset ι} {d : ℕ} {core : List (Fin m × Bool)} {coreRoot : FreeGroup (Fin m)}
    {A B : FreeGroup (Fin m)}
    {activeOcc : ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {i j : ι}
    {observer newObserver : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {root newRoot : FreeGroup (Fin m)} {left right newLeft newRight : List (Fin m × Bool)}
    (hO : RankTurnObserverHypotheses m n r E S d core coreRoot A activeOcc j observer root left
        right)
    (hi : i ∈ S)
    (ht : RankTurnOccurrenceTransportHypotheses m n r E i j d B observer root core left right
      newObserver newRoot newLeft newRight) :
    (∀ k ∈ S.erase i, E k j → k < j → 31 * d ≤ newLeft.length) ∧
      (∀ k ∈ S.erase i, E k j → j < k → 31 * d ≤ newRight.length) := by
  have hne : j ≠ i := fun heq => hO.inactive (heq.symm ▸ hi)
  have hforward {a b : ι} (he : E a b) (hab : a < b) : a ⋖ b := by
    rcases (hE a b).mp he with h | h
    · exact h
    · exact False.elim (lt_asymm hab h.lt)
  have hbackward {a b : ι} (he : E a b) (hba : b < a) : b ⋖ a := by
    rcases (hE a b).mp he with h | h
    · exact False.elim (lt_asymm hba h.lt)
    · exact h
  constructor
  · intro k hk hkj hkjOrder
    rcases lt_trichotomy j i with hji | hji | hij
    · rw [(ht.before_context hji).2]
      exact hO.reserve_left k (Finset.mem_of_mem_erase hk) hkj hkjOrder
    · exact False.elim (hne hji)
    · by_cases hedge : E i j
      · have hki : k = i := (hforward hkj hkjOrder).unique_left (hforward hedge hij)
        exact False.elim (Finset.ne_of_mem_erase hk hki)
      · rw [(ht.noninteracting hedge).2.2.1]
        exact hO.reserve_left k (Finset.mem_of_mem_erase hk) hkj hkjOrder
  · intro k hk hkj hjk
    rcases lt_trichotomy i j with hij | hij | hji
    · rw [(ht.after_context hij).2]
      exact hO.reserve_right k (Finset.mem_of_mem_erase hk) hkj hjk
    · exact False.elim (hne hij.symm)
    · by_cases hedge : E i j
      · have hki : k = i := (hbackward hkj hjk).unique_right (hbackward hedge hji)
        exact False.elim (Finset.ne_of_mem_erase hk hki)
      · rw [(ht.noninteracting hedge).2.2.2]
        exact hO.reserve_right k (Finset.mem_of_mem_erase hk) hkj hjk

end BurnsideX.Proof
