/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Brownian growth exponent -/

@[expose] public section

open Set
universe u v

namespace PathLaws

/-- The allowable exponents between one half and one for polynomial path growth. -/
noncomputable abbrev BrownianGrowthExponent := Ioo (1 / 2 : ℝ) 1

end PathLaws

end
