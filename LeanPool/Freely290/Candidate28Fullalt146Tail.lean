/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GeneratedCandidate28Fullalt146RowChecks000

/-! # Candidate 28 fullalt 146 tail

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section

namespace Freely290

theorem candidate28Fullalt146Rows_checked :
    heterogeneousRationalPeriodicRowCheck candidate28Fullalt146Criteria
        candidate28Fullalt146Pieces candidate28Fullalt146Rows =
      true :=
  by
  apply heterogeneousRationalPeriodicRowCheck_of_blocks _ _ _ (by decide) 1 (by decide)
  intro b
  fin_cases b
  · exact candidate28Fullalt146RowCheck0000

/-- The candidate 28 fullalt 146 tail data used to prove representability. -/
def candidate28Fullalt146Tail :
    HeterogeneousRationalPeriodicTailCertificate candidate28Fullalt146Matrix
    where
  count := 1
  sources := candidate28Fullalt146Sources
  criteria := candidate28Fullalt146Criteria
  pieces := candidate28Fullalt146Pieces
  period := 8
  period_pos := by decide
  source_dvd := by decide
  denominator_dvd := by decide
  rows := candidate28Fullalt146Rows
  rows_checked := candidate28Fullalt146Rows_checked

end Freely290
