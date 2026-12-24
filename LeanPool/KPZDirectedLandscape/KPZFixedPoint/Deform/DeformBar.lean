/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Deform.DeformFree
import Mathlib.Tactic.Ring

/-!
The extended discrete factor retains its own integer exponents.
The same pole-free disk compares the two pieces of its contour.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem deformBar_finite_contour (ε r : TASEP.Positive) (n : ℕ+) (y p : ℤ) :
    let f := deformWeight true ε r n y p
    (scaledDiscreteAiry true ε r n y p : ℂ) =
      (Real.sqrt ε.val : ℂ)⁻¹ *
        (deformRayIntegral f true (1 / 2) - deformRayIntegral f false (1 / 2) -
          deformFarIntegral f) / (2 * Real.pi * Complex.I) := by
  rw [scaledDiscreteAiry_eq_normalized_circle, deform_circle_split]
  ring

theorem deform_finite_contour (bar : Bool) (ε r : TASEP.Positive) (n : ℕ+) (y p : ℤ) :
    let f := deformWeight bar ε r n y p
    (scaledDiscreteAiry bar ε r n y p : ℂ) =
      (Real.sqrt ε.val : ℂ)⁻¹ *
        (deformRayIntegral f true (1 / 2) - deformRayIntegral f false (1 / 2) -
          deformFarIntegral f) / (2 * Real.pi * Complex.I) := by
  cases bar
  · exact deformFree_finite_contour ε r n y p
  · exact deformBar_finite_contour ε r n y p

end KPZDirectedLandscape.KPZFixedPoint
