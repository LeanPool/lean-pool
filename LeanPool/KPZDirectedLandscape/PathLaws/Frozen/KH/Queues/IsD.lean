/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PositiveTemperature
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PinnedPath
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.QueueInput
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.D
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

/-! # Is D -/

@[expose] public section


namespace PathLaws.Queues

/-- The predicate that `D` is the departure path for the specified inputs. -/
def isD (β : PositiveTemperature) (B Y D : PinnedPath) : Prop :=
  ∃ p : QueueInput β, p.val = (B, Y) ∧ ∀ y : ℝ, D y = d β p y

end PathLaws.Queues

end
