/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate28Last216Substitutions

/-! # Generated candidate 28 last 216 row checks 000

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section

namespace Freely290

theorem candidate28Last216RowCheck0000 :
    heterogeneousRationalPeriodicRowBlockCheck candidate28Last216Criteria candidate28Last216Pieces
      candidate28Last216Rows (by decide) 0 = true := by
  decide +kernel

theorem candidate28Last216RowCheck0001 :
    heterogeneousRationalPeriodicRowBlockCheck candidate28Last216Criteria candidate28Last216Pieces
      candidate28Last216Rows (by decide) 1 = true := by
  decide +kernel

theorem candidate28Last216RowCheck0002 :
    heterogeneousRationalPeriodicRowBlockCheck candidate28Last216Criteria candidate28Last216Pieces
      candidate28Last216Rows (by decide) 2 = true := by
  decide +kernel

theorem candidate28Last216RowCheck0003 :
    heterogeneousRationalPeriodicRowBlockCheck candidate28Last216Criteria candidate28Last216Pieces
      candidate28Last216Rows (by decide) 3 = true := by
  decide +kernel

end Freely290
