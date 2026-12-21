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

abbrev QueueInput (β : PositiveTemperature) :=
  {p : PinnedPath × PinnedPath // queue_domain p.1 p.2 ∧ queue_integrals β p.1 p.2}

end PathLaws.Queues

end
