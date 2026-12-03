/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SplitPrimeBinaryWindow
public import LeanPool.Freely290.SharedBinaryWindowBasisR256Via512

/-! # Candidate 27 binary initial r256 from 916

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The coefficients of the form checked in the candidate 27 binary initial 916 tests. -/
def candidate27BinaryInitial916C : SplitBinaryQuartic :=
  ⟨-1, -2, -1, -1, 5, 1, 29⟩
/-- The integer coordinate pairs for the candidate 27 binary initial 916 tests. -/
def candidate27BinaryInitial916Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (2, 0), (0, 1), (-1, 1), (1, 1), (3, 0), (2, 1), (-2, 1), (3, 1),
    (-3, 1), (4, 0), (4, 1), (-4, 1), (5, 0), (-1, 2), (2, 2), (-2, 2), (3, 2), (6, 1),
    (-6, 1)]
theorem candidate27BinaryInitial916Checked :
    (candidate27BinaryInitial916C.sharedWindow sharedBinaryWindowBasisR256Via512
            candidate27BinaryInitial916Pairs |||
          (fourMultipleMask 14 ||| smallExceptionMask splitPrimeWindowExceptions)) &&&
        (2 ^ 36122 - 1) =
      2 ^ 36122 - 1 :=
  by decide +kernel

/-- The coefficients of the form checked in the candidate 27 binary initial 939 tests. -/
def candidate27BinaryInitial939C : SplitBinaryQuartic :=
  ⟨-1, 0, -1, -1, 5, -2, 29⟩
/-- The integer coordinate pairs for the candidate 27 binary initial 939 tests. -/
def candidate27BinaryInitial939Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (-1, 1), (3, 0), (2, 1), (-2, 1), (3, 1),
    (4, 0), (-3, 1), (4, 1), (-4, 1), (0, 2), (5, 0), (2, 2), (-1, 2), (3, 2), (6, 1)]
theorem candidate27BinaryInitial939Checked :
    (candidate27BinaryInitial939C.sharedWindow sharedBinaryWindowBasisR256Via512
            candidate27BinaryInitial939Pairs |||
          (fourMultipleMask 14 ||| smallExceptionMask splitPrimeWindowExceptions)) &&&
        (2 ^ 35037 - 1) =
      2 ^ 35037 - 1 :=
  by decide +kernel

end Freely290
