/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.RationalPeriodicAdaptiveTail
public import LeanPool.Freely290.NaturalShortcutPeriodicSources

/-! # Candidate 22 natural 34 core

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 22 natural 34 computation. -/
def candidate22Natural34Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, -1], ![0, 2, -2, -3], ![0, 0, 5, 0], ![0, 0, 0, 7]]

/-- The candidate 22 natural 34 changes data used in the quadratic-form certificates. -/
def candidate22Natural34Changes (i : Fin 5) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![1, 0, 1, -10], ![0, 3, 0, -6], ![0, 0, 0, -9], ![-1, 0, 2, -2]],
          ![![1, 0, 1, 10], ![0, 3, 0, 6], ![0, 0, 0, 9], ![-1, 0, 2, 2]],
          ![![1, 1, -4, -10], ![0, -3, 0, -6], ![0, 0, 0, -9], ![-1, -1, 1, -2]],
          ![![3, 1, -4, -10], ![0, -3, 0, -6], ![0, 0, 0, -9], ![0, -1, 1, -2]],
          ![![1, 1, -4, 10], ![0, -3, 0, 6], ![0, 0, 0, 9], ![-1, -1, 1, 2]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    i.val 0

theorem candidate22Natural34Changes_checked :
    ∀ i : Fin 5,
      scaledMatrixTransferCheck candidate22Natural34Matrix
          (scaledTernaryPlusMatrix (oneTwoThreeCrossNeighborSevenMatrix) 1 29)
          (candidate22Natural34Changes i) 3 =
        true :=
  by decide +kernel

/-- The candidate 22 natural 34 good data used in the quadratic-form certificates. -/
def candidate22Natural34Good (w : Fin 4) (n : ℤ) : Bool :=
  decide
    ((w.val, n % 3) ∈ ([(0, 2), (1, 0), (1, 1), (2, 0), (2, 1), (3, 2)] : List (ℕ × ℤ)))

theorem candidate22Natural34Good_periodic (w : Fin 4) (n : ℤ) :
    candidate22Natural34Good w (n % 3) = candidate22Natural34Good w n := by
  simp only [candidate22Natural34Good, Int.emod_emod]

/-- The finite residue data for candidate 22 natural 34. -/
def candidate22Natural34Rows (r : Fin 300) : Fin 4 :=
  ⟨(((freelyPackedNat%[
      0x1450441450842450441490,
      0x44085c44146078105044145044149044145044142074145084e4404414504418,
      0x5044145048145084d45044149004145044146048145044245040145044185c44
    ] :
            ℕ) >>>
          (2 * r.val)) %
        4) %
      4,
    Nat.mod_lt _ (by decide)⟩

theorem candidate22Natural34Rows_checked :
    rationalPeriodicTailRowCheck (naturalShortcutCrossFiveNeighborPeriodic) 29 261
        candidate22Natural34Rows candidate22Natural34Good =
      true :=
  by decide +kernel

end Freely290
