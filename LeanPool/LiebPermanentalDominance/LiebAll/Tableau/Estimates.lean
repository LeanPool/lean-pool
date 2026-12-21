/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Cell

/-! # Short-support hypotheses for the comparison on a shape interval -/

public section

namespace Lieb.Tableau.Machine

open LiebAll.Cycles.Bands

variable {n : ℕ}

/-- The two short-support hypotheses in the band comparison. -/
@[expose] def Estimates (p : Nat.Partition n) (z : Cell) (t : Targets) : Prop :=
  (∀ j ≤ 20, Tableau.mass p j ≤ ratio (z.initial j)) ∧
  (∀ k, 1 ≤ k → k ≤ 10 → units * shortCoeff p (matchCap n k) k ≤ t.head k)

end Lieb.Tableau.Machine
