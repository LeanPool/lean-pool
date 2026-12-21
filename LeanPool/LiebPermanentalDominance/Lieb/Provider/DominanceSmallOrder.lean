/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Frozen.NormImmanant
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Permanent

import LeanPool.LiebPermanentalDominance.Lieb.Durfee.BoundedDurfee

/-!
# Provider for `Lieb.normImmanant_le_permanent_of_le_63`

Discharges the frozen small-order anchor `Lieb/Frozen/DominanceSmallOrder.lean` from
`Lieb.Durfee.BoundedDurfee`.
-/

public section

namespace Lieb.Provider

open scoped ComplexOrder

/-- Provider theorem for the frozen small-order anchor
`Lieb.normImmanant_le_permanent_of_le_63`. -/
theorem normImmanant_le_permanent_of_le_63 :
    ∀ n : ℕ, n ≤ 63 → ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
      ∀ p : Nat.Partition n,
        (normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
          (normImmanant p A).re ≤ A.permanent.re :=
  Lieb.Durfee.normImmanant_le_permanent_of_le_63

end Lieb.Provider
