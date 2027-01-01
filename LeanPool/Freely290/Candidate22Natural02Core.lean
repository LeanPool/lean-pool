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
public import LeanPool.Freely290.RationalPeriodicTailRowBlocks

/-! # Candidate 22 natural 02 core

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 22 natural 02 computation. -/
def candidate22Natural02Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, -4], ![0, 2, -2, -1], ![0, 0, 5, 2], ![0, 0, 0, 7]]

/-- The candidate 22 natural 02 changes data used in the quadratic-form certificates. -/
def candidate22Natural02Changes (i : Fin 18) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![4, 0, -20, -8], ![0, -8, 0, 0], ![4, 0, -4, 0], ![0, 0, -8, 0]],
          ![![4, 4, 16, -8], ![0, 8, 0, 0], ![4, 4, 0, 0], ![0, 0, 8, 0]],
          ![![8, 2, -22, -4], ![0, -8, 0, 0], ![0, -2, -2, -4], ![0, 0, -8, 0]],
          ![![2, -4, 20, -8], ![-4, -8, 8, 0], ![2, -4, 4, 0], ![0, 0, 8, 0]],
          ![![4, -2, 4, -14], ![0, 4, -8, -4], ![4, 2, -4, -2], ![0, -4, 0, -4]],
          ![![1, -19, 6, -3], ![2, -2, -8, 2], ![-1, -5, 2, 3], ![-2, -6, 0, -2]],
          ![![1, -19, 6, 3], ![2, -2, -8, -2], ![-1, -5, 2, -3], ![-2, -6, 0, 2]],
          ![![1, -5, -17, -8], ![6, 2, -6, 0], ![1, -5, -1, 0], ![0, 0, -8, 0]],
          ![![6, 0, 5, -13], ![4, 8, -6, -2], ![2, 0, -5, -3], ![4, 0, 2, -2]],
          ![![6, 0, 5, 13], ![4, 8, -6, 2], ![2, 0, -5, 3], ![4, 0, 2, 2]],
          ![![1, 20, -7, -3], ![2, 4, 6, 2], ![-1, 4, -1, 3], ![-2, 4, 2, -2]],
          ![![1, 20, -7, 3], ![2, 4, 6, -2], ![-1, 4, -1, -3], ![-2, 4, 2, 2]],
          ![![1, 6, 16, -8], ![6, 4, 0, 0], ![1, 6, 0, 0], ![0, 0, 8, 0]],
          ![![8, -1, 17, -2], ![0, -6, 6, 4], ![0, -5, 5, -2], ![0, 0, 8, 0]],
          ![![1, -4, -21, -3], ![2, 0, -2, -6], ![3, 4, -7, -1], ![-2, 0, -6, -2]],
          ![![1, -4, -21, 3], ![2, 0, -2, 6], ![3, 4, -7, 1], ![-2, 0, -6, 2]],
          ![![5, -7, -16, -5], ![-2, -2, 0, -6], ![3, -1, 0, -3], ![2, 2, -8, -2]],
          ![![5, -7, -16, 5], ![-2, -2, 0, 6], ![3, -1, 0, 3], ![2, 2, -8, 2]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    i.val 0

theorem candidate22Natural02Changes_checked :
    ∀ i : Fin 18,
      scaledMatrixTransferCheck candidate22Natural02Matrix
          (scaledTernaryPlusMatrix (oneTwoThreeNeighborSeventeenMatrix) 1 1)
          (candidate22Natural02Changes i) 8 =
        true :=
  by decide +kernel

/-- The candidate 22 natural 02 good data used in the quadratic-form certificates. -/
def candidate22Natural02Good (w : Fin 3) (n : ℤ) : Bool :=
  decide
    ((w.val, n % 8) ∈
      ([(0, 1), (0, 2), (0, 5), (0, 6), (1, 1), (1, 2), (1, 3), (1, 5), (1, 6), (1, 7),
          (2, 3), (2, 7)] :
        List (ℕ × ℤ)))

theorem candidate22Natural02Good_periodic (w : Fin 3) (n : ℤ) :
    candidate22Natural02Good w (n % 8) = candidate22Natural02Good w n := by
  simp only [candidate22Natural02Good, Int.emod_emod]

/-- The finite residue data for candidate 22 natural 02. -/
def candidate22Natural02Rows (r : Fin 2312) : Fin 3 :=
  ⟨(((freelyPackedNat%[
      0x4040,
      0x4040404040409040404040404040404040404040404040404040404040404040,
      0x4040404040404040404040404040404040404040404040404040404040444040,
      0x4040404040400040404090404040444040404040404040404040404040404040,
      0x4040404040404040404040409040404040404040404040404040404040904040,
      0x4040404040404040404040404040804040404440404040404040404040404090,
      0x4040404040404040404040404040404090404040444040404040404040404040,
      0x4040404040444040404040404040404040409040404040404040404040404040,
      0x4040404040404044404040404040404040404040404040404440404040404040,
      0x4040404040404040404040404040404040404040404090404040444040404040,
      0x4040404040404090404040404040404040404040404040404040404040404040,
      0x4040404040404040404040404040404040404040404040404040404040404440,
      0x4040404040404000404040904040404440404040404040404040404040404040,
      0x4040404040404040404040404090404040404040404040404040404040409040,
      0x4040404040404040404040404040408040404044404040404040404040404040,
      0x9040404040404040404040404040404040904040404440404040404040404040,
      0x4040404040404440404040404040404040404090404040404040404040404040,
      0x4040404040404040444040404040404040404040404040404044404040404040,
      0x4040404040404040404040404040404040404040404040904040404440404040
    ] :
            ℕ) >>>
          (2 * r.val)) %
        4) %
      3,
    Nat.mod_lt _ (by decide)⟩

theorem candidate22Natural02Rows_checked :
    rationalPeriodicTailRowCheck (naturalShortcutSeventeenPeriodic) 1 4
        candidate22Natural02Rows candidate22Natural02Good =
      true :=
  rationalPeriodicTailRowCheck_of_blocks _ _ _ _ _ 73 (by decide) (by decide +kernel)

end Freely290
