/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerRun

/-! # One actual observed label, below canonical replay -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A proof bundle presenting one actual selected label and its two
minimizing-row costs, without implementing a profile or choosing a default. -/
structure RankWinnerObservedLabelHypotheses (m n s : ℕ) (A : FreeGroup (Fin m))
    (falseCost trueCost : ℚ) (bit : Bool) : Prop where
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
      falseCost = cost j (minimum j false).1 false (minimum j false).2 ∧
      trueCost = cost j (minimum j true).1 true (minimum j true).2 ∧ bit = choice j.val

end BurnsideX.Proof
