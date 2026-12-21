/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PinnedPath
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.QueueDomainCondition
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

/-! # Queue domain -/

@[expose] public section


namespace PathLaws.Queues

/-- Pairs of pinned paths satisfying the left-tail condition for the queue map. -/
abbrev QueueDomain := {p : PinnedPath × PinnedPath // queueDomain p.1 p.2}

end PathLaws.Queues

end
