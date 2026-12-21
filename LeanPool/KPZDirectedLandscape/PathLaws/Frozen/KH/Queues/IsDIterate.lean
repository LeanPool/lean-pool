/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PositiveTemperature
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PinnedPath
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.IsD
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

/-! # Is D iterate -/

@[expose] public section


namespace PathLaws.Queues

/-- The relation defining the departure path obtained by iterating the queue transform. -/
def isDIterate (β : PositiveTemperature) :
    (n : ℕ) → (Fin (n + 1) → PinnedPath) → PinnedPath → Prop
  | 0, Y, η => η = Y 0
  | n + 1, Y, η => ∃ Z : PinnedPath,
      isDIterate β n (fun i => Y i.succ) Z ∧ isD β (Y 0) Z η

end PathLaws.Queues

end
