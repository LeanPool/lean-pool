/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Frozen.DurfeeRank
public import LeanPool.LiebPermanentalDominance.Lieb.Frozen.NormImmanant
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Permanent

import LeanPool.LiebPermanentalDominance.Lieb.Durfee.BoundedDurfee

/-!
# Provider for `Lieb.normImmanant_le_permanent_of_durfeeRank_le_seven`

Discharges the frozen bounded-Durfee-rank anchor `Lieb/Frozen/DominanceBoundedDurfee.lean` from
`Lieb.Durfee.BoundedDurfee`.
-/

public section

namespace Lieb.Provider

open scoped ComplexOrder

/-- Provider theorem for the frozen bounded-Durfee-rank anchor
`Lieb.normImmanant_le_permanent_of_durfeeRank_le_seven`. -/
theorem normImmanant_le_permanent_of_durfeeRank_le_seven :
    ∀ n : ℕ, ∀ p : Nat.Partition n, Lieb.partitionDurfeeRank p ≤ 7 →
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
        (normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
          (normImmanant p A).re ≤ A.permanent.re :=
  Lieb.Durfee.normImmanant_le_permanent_of_durfeeRank_le_seven

end Lieb.Provider
