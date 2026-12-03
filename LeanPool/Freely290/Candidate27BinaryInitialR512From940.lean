/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SplitPrimeBinaryWindow
public import LeanPool.Freely290.SharedBinaryWindowBasisR512

/-! # Candidate 27 binary initial r512 from 940

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The coefficients of the form checked in the candidate 27 binary initial 940 tests. -/
def candidate27BinaryInitial940C : SplitBinaryQuartic :=
  ⟨-1, -1, -1, -1, 5, 1, 29⟩
/-- The integer coordinate pairs for the candidate 27 binary initial 940 tests. -/
def candidate27BinaryInitial940Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (2, 0), (0, 1), (-1, 1), (1, 1), (3, 0), (-2, 1), (2, 1), (-3, 1),
    (3, 1), (4, 0), (-4, 1), (4, 1), (0, 2), (5, 0), (-1, 2), (1, 2), (-2, 2), (2, 2),
    (-5, 1), (-6, 1)]
theorem candidate27BinaryInitial940Checked :
    (candidate27BinaryInitial940C.sharedWindow sharedBinaryWindowBasisR512
            candidate27BinaryInitial940Pairs |||
          (fourMultipleMask 15 ||| smallExceptionMask splitPrimeWindowExceptions)) &&&
        (2 ^ 120927 - 1) =
      2 ^ 120927 - 1 :=
  by decide +kernel

/-- The coefficients of the form checked in the candidate 27 binary initial 941 tests. -/
def candidate27BinaryInitial941C : SplitBinaryQuartic :=
  ⟨-1, -1, -1, 0, 5, -1, 29⟩
/-- The integer coordinate pairs for the candidate 27 binary initial 941 tests. -/
def candidate27BinaryInitial941Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (-1, 1), (3, 0), (2, 1), (-2, 1), (3, 1),
    (4, 0), (-3, 1), (4, 1), (-4, 1), (0, 2), (5, 0), (1, 2), (-1, 2), (5, 1), (3, 2),
    (-5, 1), (-3, 2), (5, 2)]
theorem candidate27BinaryInitial941Checked :
    (candidate27BinaryInitial941C.sharedWindow sharedBinaryWindowBasisR512
            candidate27BinaryInitial941Pairs |||
          (fourMultipleMask 15 ||| smallExceptionMask splitPrimeWindowExceptions)) &&&
        (2 ^ 71571 - 1) =
      2 ^ 71571 - 1 :=
  by decide +kernel

end Freely290
