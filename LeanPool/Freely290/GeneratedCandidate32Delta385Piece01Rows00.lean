/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32Delta385Substitutions

/-! # Generated candidate 32 delta 385 piece 01 rows 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

theorem candidate32Delta385Piece01RowBlock000_checked :
    rationalPeriodicConditionalRowBlockCheck candidate32Delta385EighteenPeriodic
        candidate32Delta385Piece01Substitution 1485 candidate32Delta385Piece01Eligible
        candidate32Delta385Piece01Rows 0 =
      true :=
  by decide +kernel

theorem candidate32Delta385Piece01RowBlock001_checked :
    rationalPeriodicConditionalRowBlockCheck candidate32Delta385EighteenPeriodic
        candidate32Delta385Piece01Substitution 1485 candidate32Delta385Piece01Eligible
        candidate32Delta385Piece01Rows 1 =
      true :=
  by decide +kernel

theorem candidate32Delta385Piece01RowBlock002_checked :
    rationalPeriodicConditionalRowBlockCheck candidate32Delta385EighteenPeriodic
        candidate32Delta385Piece01Substitution 1485 candidate32Delta385Piece01Eligible
        candidate32Delta385Piece01Rows 2 =
      true :=
  by decide +kernel

theorem candidate32Delta385Piece01RowBlock003_checked :
    rationalPeriodicConditionalRowBlockCheck candidate32Delta385EighteenPeriodic
        candidate32Delta385Piece01Substitution 1485 candidate32Delta385Piece01Eligible
        candidate32Delta385Piece01Rows 3 =
      true :=
  by decide +kernel

end Freely290
