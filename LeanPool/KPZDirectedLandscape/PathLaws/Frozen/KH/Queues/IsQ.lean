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
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.Q
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

/-! # Is Q -/

@[expose] public section


namespace PathLaws.Queues

/-- The predicate that `Q` is the workload path for the specified inputs. -/
def isQ (β : PositiveTemperature) (B Y : PinnedPath) (Q : C(ℝ, ℝ)) : Prop :=
  ∃ p : QueueInput β, p.val = (B, Y) ∧ ∀ y : ℝ, Q y = q β p y

end PathLaws.Queues

end
