/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26Fullalt192Substitutions

/-! # Generated candidate 26 fullalt 192 row checks 005

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

theorem candidate26Fullalt192RowCheck0020 :
    heterogeneousRationalPeriodicRowBlockCheck candidate26Fullalt192Criteria
        candidate26Fullalt192Pieces candidate26Fullalt192Rows (by decide) 20 =
      true :=
  by decide +kernel

theorem candidate26Fullalt192RowCheck0021 :
    heterogeneousRationalPeriodicRowBlockCheck candidate26Fullalt192Criteria
        candidate26Fullalt192Pieces candidate26Fullalt192Rows (by decide) 21 =
      true :=
  by decide +kernel

end Freely290
