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
import LeanPool.LiebPermanentalDominance.LiebAll.Assembly.Dominance

/-! # Ordinary permanental dominance at every positive order -/

public section

namespace Lieb

open scoped ComplexOrder

theorem normImmanant_le_permanent :
    ∀ n : ℕ, 1 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
      ∀ p : Nat.Partition n,
        (normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
          (normImmanant p A).re ≤ A.permanent.re :=
  by exact Lieb.AllOrders.dominance

end Lieb
