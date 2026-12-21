/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32SevenMixedOrbit391Core
import LeanPool.Freely290.ResidueGridReplay

/-! # Generated candidate 32 seven mixed orbit 391 selectors 03

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section

namespace Freely290

open scoped ResidueGridReplay

/-- The finite choice of a certified representation in the candidate 32 seven mixed orbit 391
selector 9 a 06 table.
-/
def candidate32SevenMixedOrbit391Selector9A06 (b c : Fin 7) : Fin 15 :=
  (#[0, 0, 6, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Array (Fin 15)).getD
    (7 * b.val + c.val) 0

theorem candidate32SevenMixedOrbit391Selector9A06_checked :
    rationalPeriodicResidueBlockCheck (((2 : ℤ) • (oneTwoThreeCrossMatrix))) 7 330
        candidate32SevenMixedOrbit391Changes (candidate32SevenMixedOrbit391Good 9) 9 6
        candidate32SevenMixedOrbit391Selector9A06 =
      true :=
  by decide +kernel

end Freely290
