/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanWords
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerOutputInterface
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerProfileFrame
public import LeanPool.BurnsideX.ART.Semicanonical.WinnerSetOrder

/-! # The actual finite computation defining a winner output

A run retains the full ≥78 occurrence family, both actual signed orientations,
the certified policies, actual minimizing corners and the positioned six-word
tie comparison. No bound on the output and no quotient classification is part
of the defining characterization. Those are proved from a realized run.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

/-- Basic obligation: the deferred relation means precisely an actual finite
run in the preceding canonical μ domain. This does not assert that a run
exists or that different runs have the same output. All certification uses
the single sequence appearing in the run's policy certificate. -/
theorem isRankWinnerOutput_iff {m : ℕ} (n s : ℕ) (A B : FreeGroup (Fin m)) :
    IsRankWinnerOutput n s A B ↔
    A ∈ canonicalWords n (s - 1) ∧ ¬HasLargeRankPower n s ((n : ℚ) - 123) A ∧
    ∃ (N : ℕ) (lengths : Fin N → ℕ),
    ∃ cores : Fin N → List (Fin m × Bool), ∃ coreRoots : Fin N → FreeGroup (Fin m),
    ∃ words : Finset (Fin N) → FreeGroup (Fin m),
    ∃ familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m),
    ∃ familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool),
    ∃ sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m),
    ∃ signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m),
    ∃ signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool),
    ∃ sideCores : Fin N → Bool → List (Fin m × Bool),
    ∃ sideCoreRoots : Fin N → Bool → FreeGroup (Fin m),
    ∃ cost : Fin N → Bool → Bool → Bool → ℚ,
    ∃ interacts : Fin N → Fin N → Prop,
    ∃ allowedLeft allowedRight : Fin N → Bool → Prop,
    ∃ minimum : Fin N → Bool → Bool × Bool,
    ∃ corners : Fin N → Bool → Finset (Fin N), ∃ choice : ℕ → Bool,
      RankWinnerRunHypotheses m n s N A lengths cores coreRoots words familyOcc familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice ∧
        B = words (Finset.univ.filter (fun i : Fin N => choice i.val = true)) := by
  rfl

end BurnsideX.Proof
