/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28Fullalt146Substitutions

/-! # Generated candidate 28 fullalt 146 row checks 000

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

theorem candidate28Fullalt146RowCheck0000 :
    heterogeneousRationalPeriodicRowBlockCheck candidate28Fullalt146Criteria
        candidate28Fullalt146Pieces candidate28Fullalt146Rows (by decide) 0 =
      true :=
  by decide +kernel

end Freely290
