/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26Rational053Substitutions

/-! # Generated candidate 26 rational 053 row checks 000

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

theorem candidate26Rational053RowCheck0000 :
    heterogeneousRationalPeriodicRowBlockCheck candidate26Rational053Criteria
        candidate26Rational053Pieces candidate26Rational053Rows (by decide) 0 =
      true :=
  by decide +kernel

theorem candidate26Rational053RowCheck0001 :
    heterogeneousRationalPeriodicRowBlockCheck candidate26Rational053Criteria
        candidate26Rational053Pieces candidate26Rational053Rows (by decide) 1 =
      true :=
  by decide +kernel

theorem candidate26Rational053RowCheck0002 :
    heterogeneousRationalPeriodicRowBlockCheck candidate26Rational053Criteria
        candidate26Rational053Pieces candidate26Rational053Rows (by decide) 2 =
      true :=
  by decide +kernel

theorem candidate26Rational053RowCheck0003 :
    heterogeneousRationalPeriodicRowBlockCheck candidate26Rational053Criteria
        candidate26Rational053Pieces candidate26Rational053Rows (by decide) 3 =
      true :=
  by decide +kernel

end Freely290
