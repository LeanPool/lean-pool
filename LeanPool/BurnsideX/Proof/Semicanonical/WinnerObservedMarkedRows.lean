/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerObservedRows
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationNeighborMask

/-! # Actual word transport before reading admissible row values -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- One actual full end run, with both directions of admissible row-word
transport and a common period length. All candidate data are parameters. -/
structure RankWinnerObservedMarkedRowsHypotheses (m n s : ℕ) (A : FreeGroup (Fin m))
    (period : ℕ) (rowWord : Bool → Bool × Bool → List (Fin m × Bool)) (allowed : Bool × Bool
        → Prop) : Prop where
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
      period = lengths j ∧ ∀ own : Bool,
        (∀ p : Bool × Bool, allowed p → ∃ q : Bool × Bool,
          allowedLeft j q.1 ∧ allowedRight j q.2 ∧
            (signedOcc (if own then insert j (Finset.univ.filter (fun i : Fin M =>
              (i ⋖ j ∧ q.1 = true) ∨ (j ⋖ i ∧ q.2 = true)))
            else Finset.univ.filter (fun i : Fin M =>
              (i ⋖ j ∧ q.1 = true) ∨ (j ⋖ i ∧ q.2 = true))) j).2.1 = rowWord own p) ∧
        (∀ q : Bool × Bool, allowedLeft j q.1 ∧ allowedRight j q.2 →
          ∃ p : Bool × Bool, allowed p ∧ rowWord own p =
            (signedOcc (if own then insert j (Finset.univ.filter (fun i : Fin M =>
              (i ⋖ j ∧ q.1 = true) ∨ (j ⋖ i ∧ q.2 = true)))
            else Finset.univ.filter (fun i : Fin M =>
              (i ⋖ j ∧ q.1 = true) ∨ (j ⋖ i ∧ q.2 = true))) j).2.1)

/-- Read admissible values from the actual transported words. -/
theorem RankWinnerObservedMarkedRowsHypotheses.to_rows {m n s : ℕ}
    {A : FreeGroup (Fin m)} {period : ℕ}
    {rowWord : Bool → Bool × Bool → List (Fin m × Bool)}
    {allowed : Bool × Bool → Prop} {rowCost : Bool → Bool × Bool → ℚ}
    (h : RankWinnerObservedMarkedRowsHypotheses m n s A period rowWord allowed)
    (hvalues : ∀ own p, rowCost own p = (rowWord own p).length / (period : ℚ)) :
    RankWinnerObservedRowsHypotheses m n s A rowCost allowed := by
  obtain ⟨M, lengths, cores, coreRoots, words, familyOcc, familyRoots,
    familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots,
    signedLeft, signedRight, sideCores, sideCoreRoots, cost, interacts,
    allowedLeft, allowedRight, minimum, corners, choice, j, hRun, hperiod, hwords⟩ := h.realizes
  refine ⟨⟨M, lengths, cores, coreRoots, words, familyOcc, familyRoots,
    familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots,
    signedLeft, signedRight, sideCores, sideCoreRoots, cost, interacts,
    allowedLeft, allowedRight, minimum, corners, choice, j, hRun, ?_⟩⟩
  intro own
  constructor
  · intro p hp
    obtain ⟨q, hqL, hqR, hword⟩ := (hwords own).1 p hp
    refine ⟨q, hqL, hqR, ?_⟩
    rw [hvalues, hperiod, ← hword]
    exact (rank_certification_measure_at_neighbor_mask hRun.tables j own q).symm
  · intro q hq
    obtain ⟨p, hp, hword⟩ := (hwords own).2 q hq
    refine ⟨p, hp, ?_⟩
    rw [hvalues, hperiod, hword]
    exact rank_certification_measure_at_neighbor_mask hRun.tables j own q

end BurnsideX.Proof
