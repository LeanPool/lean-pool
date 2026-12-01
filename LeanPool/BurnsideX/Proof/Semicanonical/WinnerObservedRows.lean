/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerObservedLabelInterface

/-! # Actual admissible row values at one observed label of a full run

All data in the realizing run are witnesses. The two directions concern
actual admissible rows, before any equality of minima or choice of a bit.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A supplied row table and domain have the same admissible values, for
both own bits, as one actual label of ONE complete winner run. No value of
an inadmissible row is used to infer feasibility. -/
structure RankWinnerObservedRowsHypotheses (m n s : ℕ) (A : FreeGroup (Fin m))
    (rowCost : Bool → Bool × Bool → ℚ) (allowed : Bool × Bool → Prop) : Prop where
  realizes :
    ∃ (M : ℕ) (lengths : Fin M → ℕ),
    ∃ cores : Fin M → List (Fin m × Bool), ∃ coreRoots : Fin M → FreeGroup (Fin m),
    ∃ words : Finset (Fin M) → FreeGroup (Fin m),
    ∃ familyOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ familyRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ familyLeft familyRight : Finset (Fin M) → Fin M → List (Fin m × Bool),
    ∃ sideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ sideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ signedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ signedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ signedLeft signedRight : Finset (Fin M) → Fin M → List (Fin m × Bool),
    ∃ sideCores : Fin M → Bool → List (Fin m × Bool),
    ∃ sideCoreRoots : Fin M → Bool → FreeGroup (Fin m),
    ∃ cost : Fin M → Bool → Bool → Bool → ℚ,
    ∃ interacts : Fin M → Fin M → Prop,
    ∃ allowedLeft allowedRight : Fin M → Bool → Prop,
    ∃ minimum : Fin M → Bool → Bool × Bool,
    ∃ corners : Fin M → Bool → Finset (Fin M), ∃ choice : ℕ → Bool, ∃ j : Fin M,
      RankWinnerRunHypotheses m n s M A lengths cores coreRoots words familyOcc familyRoots
        familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
        sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice ∧
      ∀ own : Bool,
        (∀ p : Bool × Bool, allowed p → ∃ q : Bool × Bool,
          allowedLeft j q.1 ∧ allowedRight j q.2 ∧
            cost j q.1 own q.2 = rowCost own p) ∧
        (∀ q : Bool × Bool, allowedLeft j q.1 ∧ allowedRight j q.2 →
          ∃ p : Bool × Bool, allowed p ∧ rowCost own p = cost j q.1 own q.2)

/-- Both transported minimum values belong to the SAME observed full run.
The minimizing rows themselves need not coincide. -/
theorem RankWinnerObservedRowsHypotheses.observed_minima {m n s : ℕ}
    {A : FreeGroup (Fin m)} {rowCost : Bool → Bool × Bool → ℚ}
    {allowed : Bool × Bool → Prop}
    (h : RankWinnerObservedRowsHypotheses m n s A rowCost allowed)
    (oldMinimum : Bool → Bool × Bool)
    (hallowed : ∀ own, allowed (oldMinimum own))
    (hmin : ∀ own p, allowed p → rowCost own (oldMinimum own) ≤ rowCost own p) :
    ∃ bit : Bool, RankWinnerObservedLabelHypotheses m n s A
      (rowCost false (oldMinimum false)) (rowCost true (oldMinimum true)) bit := by
  obtain ⟨M, lengths, cores, coreRoots, words, familyOcc, familyRoots,
    familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots,
    signedLeft, signedRight, sideCores, sideCoreRoots, cost, interacts,
    allowedLeft, allowedRight, minimum, corners, choice, j, hRun, hrows⟩ := h.realizes
  have hvalues (own : Bool) : rowCost own (oldMinimum own) =
      cost j (minimum j own).1 own (minimum j own).2 := by
    obtain ⟨q, hqL, hqR, hqvalue⟩ := (hrows own).1 (oldMinimum own) (hallowed own)
    have hupper := hRun.minimum_le j own q ⟨hqL, hqR⟩
    rw [hqvalue] at hupper
    obtain ⟨p, hp, hpvalue⟩ := (hrows own).2 (minimum j own) (hRun.minimum_allowed j own)
    have hlower := hmin own p hp
    rw [hpvalue] at hlower
    exact le_antisymm hlower hupper
  refine ⟨choice j.val, ⟨?_⟩⟩
  exact ⟨M, lengths, cores, coreRoots, words, familyOcc, familyRoots,
    familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots,
    signedLeft, signedRight, sideCores, sideCoreRoots, cost, interacts,
    allowedLeft, allowedRight, minimum, corners, choice, j, hRun,
      hvalues false, hvalues true, rfl⟩

end BurnsideX.Proof
