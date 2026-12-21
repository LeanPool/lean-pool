/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PinnedPath
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup

/-! # Queue domain condition -/

@[expose] public section

open Filter

namespace PathLaws.Queues

/-- Positivity of the lower limiting slope of the difference at negative infinity. -/
def queueDomain (B Y : PinnedPath) : Prop :=
  (0 : EReal) < liminf (fun x : ℝ => (((Y x - B x) / x : ℝ) : EReal)) atBot

end PathLaws.Queues

end
