/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PositiveTemperature
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PinnedPath
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.QueueDomainCondition
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.QueueIntegrals
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

/-! # Queue input -/

@[expose] public section


namespace PathLaws.Queues

/-- Pairs of pinned paths satisfying the queue domain and integrability conditions. -/
abbrev QueueInput (β : PositiveTemperature) :=
  {p : PinnedPath × PinnedPath // queueDomain p.1 p.2 ∧ queueIntegrals β p.1 p.2}

end PathLaws.Queues

end
