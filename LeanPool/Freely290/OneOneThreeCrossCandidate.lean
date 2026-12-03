/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneOneThreeCrossTheorem
public import LeanPool.Freely290.TernarySubformCover

/-! # An integral isometry between the determinant-eleven neighbor and candidate five -/


@[expose] public section

namespace Freely290

/-- The integral matrix for the one one three cross candidate change computation. -/
def oneOneThreeCrossCandidateChange : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![0, 1, 0], ![1, 0, 0], ![0, 0, -1]]

theorem oneOneThreeCrossCandidateChange_checked :
    matrixChangeOfBasisCheck oneOneThreeCrossMatrix
        (ternaryUpperMatrix (ternarySubformCandidateCode 5))
        oneOneThreeCrossCandidateChange =
      true :=
  by decide +kernel

theorem oneOneThreeCross_candidate_represents_iff (n : ℕ) :
    Represents (ternarySubformCandidateForm 5) n ↔ Represents oneOneThreeCross n :=
  matrixChangeOfBasisCheck_represents_iff oneOneThreeCrossCandidateChange_checked n

theorem oneOneThreeCross_candidate_contains_cross :
    (ternarySubformCandidateForm 5).comp oneOneThreeCrossCandidateChange.toLin' =
      oneOneThreeCross :=
  by
  exact
    matrixSubformCheck_sound (A := ternaryUpperMatrix (ternarySubformCandidateCode 5))
      (B := oneOneThreeCrossMatrix) (T := oneOneThreeCrossCandidateChange)
      (by decide +kernel)

theorem oneOneThreeCross_candidate_represents_iff_not_forbidden (n : ℕ) :
    Represents (ternarySubformCandidateForm 5) n ↔ ¬OneOneThreeCrossForbidden n :=
  (oneOneThreeCross_candidate_represents_iff n).trans
    (oneOneThreeCross_represents_iff_not_forbidden n)

end Freely290
