/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GeneratedCandidate26Fullalt192RowChecks000
public import LeanPool.Freely290.GeneratedCandidate26Fullalt192RowChecks001
public import LeanPool.Freely290.GeneratedCandidate26Fullalt192RowChecks002
public import LeanPool.Freely290.GeneratedCandidate26Fullalt192RowChecks003
public import LeanPool.Freely290.GeneratedCandidate26Fullalt192RowChecks004
public import LeanPool.Freely290.GeneratedCandidate26Fullalt192RowChecks005

/-! # Candidate 26 fullalt 192 tail

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section

namespace Freely290

theorem candidate26Fullalt192Rows_checked :
    heterogeneousRationalPeriodicRowCheck candidate26Fullalt192Criteria
        candidate26Fullalt192Pieces candidate26Fullalt192Rows =
      true :=
  by
  apply heterogeneousRationalPeriodicRowCheck_of_blocks _ _ _ (by decide) 22 (by decide)
  intro b
  fin_cases b
  · exact candidate26Fullalt192RowCheck0000
  · exact candidate26Fullalt192RowCheck0001
  · exact candidate26Fullalt192RowCheck0002
  · exact candidate26Fullalt192RowCheck0003
  · exact candidate26Fullalt192RowCheck0004
  · exact candidate26Fullalt192RowCheck0005
  · exact candidate26Fullalt192RowCheck0006
  · exact candidate26Fullalt192RowCheck0007
  · exact candidate26Fullalt192RowCheck0008
  · exact candidate26Fullalt192RowCheck0009
  · exact candidate26Fullalt192RowCheck0010
  · exact candidate26Fullalt192RowCheck0011
  · exact candidate26Fullalt192RowCheck0012
  · exact candidate26Fullalt192RowCheck0013
  · exact candidate26Fullalt192RowCheck0014
  · exact candidate26Fullalt192RowCheck0015
  · exact candidate26Fullalt192RowCheck0016
  · exact candidate26Fullalt192RowCheck0017
  · exact candidate26Fullalt192RowCheck0018
  · exact candidate26Fullalt192RowCheck0019
  · exact candidate26Fullalt192RowCheck0020
  · exact candidate26Fullalt192RowCheck0021

/-- The candidate 26 fullalt 192 tail data used to prove representability. -/
def candidate26Fullalt192Tail :
    HeterogeneousRationalPeriodicTailCertificate candidate26Fullalt192Matrix
    where
  count := 1
  sources := candidate26Fullalt192Sources
  criteria := candidate26Fullalt192Criteria
  pieces := candidate26Fullalt192Pieces
  period := 704
  period_pos := by decide
  source_dvd := by decide
  denominator_dvd := by decide
  rows := candidate26Fullalt192Rows
  rows_checked := candidate26Fullalt192Rows_checked

end Freely290
