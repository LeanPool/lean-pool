/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PinnedPath
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

/-! # Path prefix -/

@[expose] public section


namespace PathLaws.Queues

/-- Restrict the finite path family to its prefix ending at index `i`. -/
def pathPrefix {n : ℕ} (Y : Fin n → PinnedPath) (i : Fin n) :
    Fin (i.val + 1) → PinnedPath :=
  fun j => Y ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt i.isLt)⟩

end PathLaws.Queues

end
