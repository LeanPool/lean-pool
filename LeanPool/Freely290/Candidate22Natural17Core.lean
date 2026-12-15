/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.RationalPeriodicAdaptiveTail
public import LeanPool.Freely290.RegularTernaryPeriodic

/-! # Candidate 22 natural 17 core

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 22 natural 17 computation. -/
def candidate22Natural17Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, -2], ![0, 2, -2, -3], ![0, 0, 5, 0], ![0, 0, 0, 7]]

/-- The candidate 22 natural 17 changes data used in the quadratic-form certificates. -/
def candidate22Natural17Changes (i : Fin 9) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![4, 2, 0, -3], ![0, 0, -4, -2], ![0, 2, 0, -1], ![0, 0, 0, -2]],
          ![![4, 2, 2, -3], ![0, 0, 4, -2], ![0, 2, 2, -1], ![0, 0, 0, -2]],
          ![![3, 2, 0, -4], ![2, 0, -4, 0], ![1, 2, 0, 0], ![2, 0, 0, 0]],
          ![![3, 1, 3, -4], ![2, -2, 2, 0], ![1, 1, 3, 0], ![2, 0, 0, 0]],
          ![![3, 4, 1, -2], ![2, 0, -4, 0], ![1, 0, -1, -2], ![2, 0, 0, 0]],
          ![![1, 3, -1, -4], ![-2, 2, -2, 0], ![1, 1, -2, 0], ![0, 2, 1, 0]],
          ![![1, 3, 4, -4], ![-2, 2, 4, 0], ![1, 1, 3, 0], ![0, 2, 1, 0]],
          ![![3, 2, 2, -4], ![2, 0, 4, 0], ![1, 2, 2, 0], ![2, 0, 0, 0]],
          ![![3, 1, -2, -4], ![2, -2, -4, 0], ![1, 1, -2, 0], ![2, 0, 0, 0]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    i.val 0

theorem candidate22Natural17Changes_checked :
    ∀ i : Fin 9,
      scaledMatrixTransferCheck candidate22Natural17Matrix
          (scaledTernaryPlusMatrix (oneOneTwoCrossMatrix) 1 1)
          (candidate22Natural17Changes i) 4 =
        true :=
  by decide +kernel

/-- The candidate 22 natural 17 good data used in the quadratic-form certificates. -/
def candidate22Natural17Good (w : Fin 7) (n : ℤ) : Bool :=
  decide
    ((w.val, n % 4) ∈ ([(0, 1), (1, 1), (2, 2), (2, 3), (6, 2), (6, 3)] : List (ℕ × ℤ)))

theorem candidate22Natural17Good_periodic (w : Fin 7) (n : ℤ) :
    candidate22Natural17Good w (n % 4) = candidate22Natural17Good w n := by
  simp only [candidate22Natural17Good, Int.emod_emod]

/-- The finite residue data for candidate 22 natural 17. -/
def candidate22Natural17Rows (r : Fin 196) : Fin 7 :=
  ⟨(((freelyPackedNat%[
      0x4804885804804804804,
      0x80480480480480c80080480480488480480c80480480480480580400c8048048,
      0x0480480580480480480480480480580480c80480480480488480480480480480
    ] :
            ℕ) >>>
          (3 * r.val)) %
        8) %
      7,
    Nat.mod_lt _ (by decide)⟩

theorem candidate22Natural17Rows_checked :
    rationalPeriodicTailRowCheck (oneOneTwoCrossPeriodic) 1 36 candidate22Natural17Rows
        candidate22Natural17Good =
      true :=
  by decide +kernel

end Freely290
