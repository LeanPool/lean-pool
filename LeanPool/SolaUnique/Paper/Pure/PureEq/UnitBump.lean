/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Sets.Opens

/-!
# The fixed interior unit bump (`eq:pure-eq#unit-bump`)

In the paper: "throughout the rest of
the paper `η₀ ∈ C_c^∞(Ω)` denotes a fixed nonnegative function such that `∫_Ω η₀ dx = 1`."

`IsUnitBump Ω η₀` expresses that `η₀` is a smooth nonnegative test function of unit integral.
Statements using a fixed bump take it as a parameter. On a nonempty open set,
`exists_isUnitBump` provides such a function.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace PLaplace.Paper

/-- `eq:pure-eq#unit-bump`: `η₀ ∈ C_c^∞(Ω)`, `η₀ ≥ 0` and
`∫_Ω η₀ dx = 1`. -/
def IsUnitBump {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (η₀ : (Fin n → ℝ) → ℝ) : Prop :=
  ContDiff ℝ ∞ η₀ ∧ HasCompactSupport η₀ ∧ tsupport η₀ ⊆ (Ω : Set (Fin n → ℝ)) ∧
    (∀ x, 0 ≤ η₀ x) ∧ ∫ x in (Ω : Set (Fin n → ℝ)), η₀ x = 1

end PLaplace.Paper

end
