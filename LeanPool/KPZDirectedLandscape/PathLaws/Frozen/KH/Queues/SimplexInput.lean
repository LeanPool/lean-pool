/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PositiveTemperature
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PinnedPath
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.SimplexIntegrals
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

/-! # Simplex input -/

@[expose] public section


namespace PathLaws.Queues

/-- Finite path families whose ordered simplex weights satisfy the integrability conditions. -/
abbrev SimplexInput (β : PositiveTemperature) (n : ℕ) :=
  {Y : Fin (n + 1) → PinnedPath // simplexIntegrals β Y}

end PathLaws.Queues

end
