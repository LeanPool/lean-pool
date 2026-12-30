/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PinnedPath

/-! # Pinned path coe fun -/

@[expose] public section


namespace PathLaws.Queues

instance pinnedPathCoeFun : CoeFun PinnedPath (fun _ => ℝ → ℝ) :=
  ⟨fun f => f.val⟩

end PathLaws.Queues

end
