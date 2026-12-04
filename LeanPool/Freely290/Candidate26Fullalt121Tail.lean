/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GeneratedCandidate26Fullalt121RowChecks000
public import LeanPool.Freely290.GeneratedCandidate26Fullalt121RowChecks001

/-! # Candidate 26 fullalt 121 tail

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section

namespace Freely290

theorem candidate26Fullalt121Rows_checked :
    heterogeneousRationalPeriodicRowCheck candidate26Fullalt121Criteria
        candidate26Fullalt121Pieces candidate26Fullalt121Rows =
      true :=
  by
  apply heterogeneousRationalPeriodicRowCheck_of_blocks _ _ _ (by decide) 6 (by decide)
  intro b
  fin_cases b
  · exact candidate26Fullalt121RowCheck0000
  · exact candidate26Fullalt121RowCheck0001
  · exact candidate26Fullalt121RowCheck0002
  · exact candidate26Fullalt121RowCheck0003
  · exact candidate26Fullalt121RowCheck0004
  · exact candidate26Fullalt121RowCheck0005

/-- The candidate 26 fullalt 121 tail data used to prove representability. -/
def candidate26Fullalt121Tail :
    HeterogeneousRationalPeriodicTailCertificate candidate26Fullalt121Matrix
    where
  count := 1
  sources := candidate26Fullalt121Sources
  criteria := candidate26Fullalt121Criteria
  pieces := candidate26Fullalt121Pieces
  period := 192
  period_pos := by decide
  source_dvd := by decide
  denominator_dvd := by decide
  rows := candidate26Fullalt121Rows
  rows_checked := candidate26Fullalt121Rows_checked

end Freely290
