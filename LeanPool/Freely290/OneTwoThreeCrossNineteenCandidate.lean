/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.OneTwoThreeCrossNineteenTheorem
public import LeanPool.Freely290.TernarySubformCover

/-! # A sufficient residue condition for candidate twelve -/

@[expose] public section

namespace Freely290

/-- The integral matrix for the one two three cross nineteen candidate change computation. -/
def oneTwoThreeCrossNineteenCandidateChange : Matrix (Fin 3) (Fin 3) ℤ :=
  1

theorem oneTwoThreeCrossNineteenCandidateChange_checked :
    matrixChangeOfBasisCheck oneTwoThreeCrossNineteenMatrix
      (ternaryUpperMatrix (ternarySubformCandidateCode 12))
      oneTwoThreeCrossNineteenCandidateChange = true := by
  decide +kernel

theorem oneTwoThreeCrossNineteen_candidate_represents_iff (n : ℕ) :
    Represents (ternarySubformCandidateForm 12) n ↔ Represents oneTwoThreeCrossNineteen n :=
  matrixChangeOfBasisCheck_represents_iff oneTwoThreeCrossNineteenCandidateChange_checked n

theorem oneTwoThreeCrossNineteen_candidate_represents_of_mod_good {n : ℕ}
    (hn : ¬ 19 ∣ n) (hmod : n % 12 ≠ 7 ∧ n % 12 ≠ 10) :
    Represents (ternarySubformCandidateForm 12) n :=
  (oneTwoThreeCrossNineteen_candidate_represents_iff n).mpr
    (oneTwoThreeCrossNineteen_represents_of_not_dvd_nineteen hn hmod)

end Freely290
