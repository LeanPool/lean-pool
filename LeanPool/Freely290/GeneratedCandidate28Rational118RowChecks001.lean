/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28Rational118Substitutions

/-! # Generated candidate 28 rational 118 row checks 001

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

theorem candidate28Rational118RowCheck0004 :
    heterogeneousRationalPeriodicRowBlockCheck candidate28Rational118Criteria
        candidate28Rational118Pieces candidate28Rational118Rows (by decide) 4 =
      true :=
  by decide +kernel

theorem candidate28Rational118RowCheck0005 :
    heterogeneousRationalPeriodicRowBlockCheck candidate28Rational118Criteria
        candidate28Rational118Pieces candidate28Rational118Rows (by decide) 5 =
      true :=
  by decide +kernel

theorem candidate28Rational118RowCheck0006 :
    heterogeneousRationalPeriodicRowBlockCheck candidate28Rational118Criteria
        candidate28Rational118Pieces candidate28Rational118Rows (by decide) 6 =
      true :=
  by decide +kernel

theorem candidate28Rational118RowCheck0007 :
    heterogeneousRationalPeriodicRowBlockCheck candidate28Rational118Criteria
        candidate28Rational118Pieces candidate28Rational118Rows (by decide) 7 =
      true :=
  by decide +kernel

end Freely290
