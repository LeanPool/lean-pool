/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.Simplex
public import Mathlib.Topology.Order.Monotone

/-! # Is compact simplex -/

@[expose] public section

open Set

namespace PathLaws.Polymer.SemiDiscrete

/-- The ordered compact simplex of H `OCYpart` is compact, including `d = 0`. -/
theorem isCompact_simplex_provider (d : ℕ) (x y : ℝ) : IsCompact (simplex d x y) := by
  exact isCompact_Icc.inter_right isClosed_monotone

end PathLaws.Polymer.SemiDiscrete

end
