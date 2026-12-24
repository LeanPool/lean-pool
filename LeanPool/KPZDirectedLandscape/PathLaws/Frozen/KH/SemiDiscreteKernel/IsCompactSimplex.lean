/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.Simplex
public import Mathlib.Topology.Order.Monotone
import LeanPool.KPZDirectedLandscape.PathLaws.KH.Provider.SemiDiscreteKernel.IsCompactSimplex

/-! # Is compact simplex -/

@[expose] public section

open Set

namespace PathLaws.Polymer.SemiDiscrete

theorem isCompact_simplex (d : ℕ) (x y : ℝ) : IsCompact (simplex d x y) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Polymer.SemiDiscrete.isCompact_simplex_provider d x y
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Polymer.SemiDiscrete

end
-- FROZEN_ANCHOR_SUFFIX_END
