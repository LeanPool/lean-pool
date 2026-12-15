/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs

/-!
# Soft strip cost and strip deficit

The initial offset is penalized in the soft strip cost. The deficit is
the nonnegative supremum of the violations of the strip lower bound
(regularity.tex, lines 342–355).
-/

public section

open MeasureTheory CurvatureVariance
open scoped NNReal ENNReal

namespace FPPLattice

/-- The soft initial-height penalty with arbitrary reference-line intercept h. -/
@[expose] noncomputable def regSoft (μ : PtNorm 1) (t b M h q : ℝ) (_hq : 0 < q)
    (a a' : ℤ) (ω : Config 1) : EReal :=
  ⨅ x : ℤ, ⨅ z : ℤ,
    ((q⁻¹ : ℝ) : EReal) * regStripCost μ t b a a' x z ω +
      ((M * |regOffset t h a x| / q ^ 2 : ℝ) : EReal)

/-- Nonnegative supremum of all defects of the strip lower bound. -/
@[expose] noncomputable def regDeficit (μ : PtNorm 1) (t b a₀ h q : ℝ) (_hq : 0 < q)
    (a a' : ℤ) (ω : Config 1) : EReal :=
  ⨆ x : ℤ, ⨆ z : ℤ, max 0
    (((a₀ * |regOffset t h a' z| / q ^ 2 - 2 * a₀ * |regOffset t h a x| / q ^ 2 : ℝ) : EReal) -
      ((q⁻¹ : ℝ) : EReal) * regStripCost μ t b a a' x z ω)

end FPPLattice

end
