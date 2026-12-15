/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Weights in the pair estimate

The longitudinal factor and the pair weight are from equation `pair` of `scales.tex`.
-/

@[expose] public section

namespace FPPLattice

/-- Time factor with separate exponents for small and large longitudinal scales. -/
noncomputable def scTimeFactor (ρ r : ℝ) : ℝ := if r ≤ 1 then r ^ ρ else r ^ (1 - ρ / 2)

/-- Joint time and height weight in the pair estimate. -/
noncomputable def scPairWeight (ρ r y : ℝ) : ℝ :=
  scTimeFactor ρ r + max 1 (r ^ ((1 - ρ) / 4)) * Real.sqrt |y|

end FPPLattice
