/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Order.Filter.Cofinite

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.PassageTime
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.ToPlane
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.PlaneNorm

/-!
# The shape-theorem norm.

Frozen statement-surface definition. Source: AH-tex 443-460 (pins in `sources/SOURCES.md`).
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman

/-- `μ` is the norm of the limit shape: almost surely `T(0, z) = μ(z) + o(|z|)` as `|z| → ∞`. -/
def IsShapeNorm (P : Measure Config) (μ : PlaneNorm) : Prop :=
  ∀ᵐ ω ∂P, Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.val (toPlane z)| / ‖toPlane z‖)
    cofinite (𝓝 0)

end AhlbergHoffman
