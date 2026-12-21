/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.BrownianTools.BrownianGrowthExponent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real

/-! # Polynomial brownian envelope -/

@[expose] public section

open Set ENNReal NNReal
universe u v

namespace PathLaws

/-- A common weighted supremum bound for the polynomial growth of the row paths. -/
noncomputable def polynomialBrownianEnvelope (θ : BrownianGrowthExponent) {n : ℕ}
    (w : Fin (n + 1) → C(ℝ, ℝ)) : ℝ≥0∞ :=
  1 + ⨆ i, ⨆ t : ℝ,
    ENNReal.ofReal (|w i t| / (1 + |t| ^ (θ : ℝ)))

end PathLaws

end
