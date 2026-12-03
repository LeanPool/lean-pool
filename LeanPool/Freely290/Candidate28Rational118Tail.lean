/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GeneratedCandidate28Rational118RowChecks000
public import LeanPool.Freely290.GeneratedCandidate28Rational118RowChecks001
public import LeanPool.Freely290.GeneratedCandidate28Rational118RowChecks002
public import LeanPool.Freely290.GeneratedCandidate28Rational118RowChecks003

/-! # Candidate 28 rational 118 tail

Finite checks and representation data for escalation candidate 28.
-/


@[expose] public section

namespace Freely290

theorem candidate28Rational118Rows_checked :
    heterogeneousRationalPeriodicRowCheck candidate28Rational118Criteria
        candidate28Rational118Pieces candidate28Rational118Rows =
      true :=
  by
  apply heterogeneousRationalPeriodicRowCheck_of_blocks _ _ _ (by decide) 13 (by decide)
  intro b
  fin_cases b
  · exact candidate28Rational118RowCheck0000
  · exact candidate28Rational118RowCheck0001
  · exact candidate28Rational118RowCheck0002
  · exact candidate28Rational118RowCheck0003
  · exact candidate28Rational118RowCheck0004
  · exact candidate28Rational118RowCheck0005
  · exact candidate28Rational118RowCheck0006
  · exact candidate28Rational118RowCheck0007
  · exact candidate28Rational118RowCheck0008
  · exact candidate28Rational118RowCheck0009
  · exact candidate28Rational118RowCheck0010
  · exact candidate28Rational118RowCheck0011
  · exact candidate28Rational118RowCheck0012

/-- The candidate 28 rational 118 tail data used to prove representability. -/
def candidate28Rational118Tail :
    HeterogeneousRationalPeriodicTailCertificate candidate28Rational118Matrix
    where
  count := 1
  sources := candidate28Rational118Sources
  criteria := candidate28Rational118Criteria
  pieces := candidate28Rational118Pieces
  period := 396
  period_pos := by decide
  source_dvd := by decide
  denominator_dvd := by decide
  rows := candidate28Rational118Rows
  rows_checked := candidate28Rational118Rows_checked

end Freely290
