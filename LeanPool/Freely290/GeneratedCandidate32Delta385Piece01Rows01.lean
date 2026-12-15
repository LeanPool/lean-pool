/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32Delta385Substitutions

/-! # Generated candidate 32 delta 385 piece 01 rows 01

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

theorem candidate32Delta385Piece01RowBlock004_checked :
    rationalPeriodicConditionalRowBlockCheck candidate32Delta385EighteenPeriodic
        candidate32Delta385Piece01Substitution 1485 candidate32Delta385Piece01Eligible
        candidate32Delta385Piece01Rows 4 =
      true :=
  by decide +kernel

theorem candidate32Delta385Piece01RowBlock005_checked :
    rationalPeriodicConditionalRowBlockCheck candidate32Delta385EighteenPeriodic
        candidate32Delta385Piece01Substitution 1485 candidate32Delta385Piece01Eligible
        candidate32Delta385Piece01Rows 5 =
      true :=
  by decide +kernel

theorem candidate32Delta385Piece01RowBlock006_checked :
    rationalPeriodicConditionalRowBlockCheck candidate32Delta385EighteenPeriodic
        candidate32Delta385Piece01Substitution 1485 candidate32Delta385Piece01Eligible
        candidate32Delta385Piece01Rows 6 =
      true :=
  by decide +kernel

end Freely290
