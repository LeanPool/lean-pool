/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PositiveTemperature
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PinnedPath
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.IsDIterate
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

/-! # D iterate domain -/

@[expose] public section


namespace PathLaws.Queues

/-- The path families for which the iterated departure map has a value. -/
def dIterateDomain (β : PositiveTemperature) (n : ℕ)
    (Y : Fin (n + 1) → PinnedPath) : Prop := ∃ η : PinnedPath, isDIterate β n Y η

end PathLaws.Queues

end
