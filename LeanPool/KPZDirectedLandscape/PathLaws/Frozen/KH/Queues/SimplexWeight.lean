/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PositiveTemperature
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PinnedPath
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Simplex weight -/

@[expose] public section


namespace PathLaws.Queues

/-- The product of the exponential weights at the successive simplex coordinates. -/
noncomputable def simplexWeight (β : PositiveTemperature) {n : ℕ}
    (Y : Fin (n + 1) → PinnedPath) (x : Fin n → ℝ) : ℝ :=
  Finset.prod Finset.univ
    (fun i : Fin n => Real.exp (β.val * (Y i.succ (x i) - Y i.castSucc (x i))))

end PathLaws.Queues

end
