/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.InverseTemperature
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.SimplexWeight
import LeanPool.KPZDirectedLandscape.PathLaws.KH.Provider.SemiDiscreteKernel.ContinuousSimplexWeight

/-! # Continuous simplex weight -/

@[expose] public section

open Set

namespace PathLaws.Polymer.SemiDiscrete

theorem continuous_simplexWeight (B : Environment) (β : InverseTemperature)
    (m : ℤ) (d : ℕ) (x y : ℝ) : Continuous (simplexWeight B β m d x y) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Polymer.SemiDiscrete.continuous_simplexWeight_provider B β m d x y
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Polymer.SemiDiscrete

end
-- FROZEN_ANCHOR_SUFFIX_END
