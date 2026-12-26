/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.UnitInterval

/-!
# The auxiliary functions `g`, `h`, `j` (`eq:gh`)

Subsection "The ratio identity": with
`t₀ ∈ [0,1]`, the functions of `τ ∈ [0,1]`
`g_{t₀}(τ) := ∫_{t₀}^τ (1-s)^{p-1} ds`, `h_{t₀}(τ) := -∫_{t₀}^τ s^{p-1} ds`,
`j_{t₀}(τ) := τ^{p-1} g_{t₀}(τ) + (1-τ)^{p-1} h_{t₀}(τ)`.

The paper defines three functions in one display; each gets its own definition. `t₀` and `τ`
range over `[0, 1]` (Mathlib's `unitInterval`), so the bases of the real powers are in `[0,1]`.
The exponent is the paper's `p`; the hypothesis `2 < p` (standing range) restricts the
definitions to the source carrier and does not enter the formulas. The oriented integral
`∫_{t₀}^τ` is Mathlib's interval integral. The quantities `J_{t₀}` and `e_b` of the next display
(`eq:Je`) are not part of this display.
-/

@[expose] public section

open MeasureTheory

namespace PLaplace.Paper

/-- `eq:gh`: `g_{t₀}(τ) = ∫_{t₀}^τ (1-s)^{p-1} ds`. -/
noncomputable def ratioG (p : ℝ) (_hp : 2 < p) (t₀ τ : unitInterval) : ℝ :=
  ∫ s in (t₀ : ℝ)..(τ : ℝ), (1 - s) ^ (p - 1)

/-- `eq:gh`: `h_{t₀}(τ) = -∫_{t₀}^τ s^{p-1} ds`. -/
noncomputable def ratioH (p : ℝ) (_hp : 2 < p) (t₀ τ : unitInterval) : ℝ :=
  -∫ s in (t₀ : ℝ)..(τ : ℝ), s ^ (p - 1)

/-- `eq:gh`: `j_{t₀}(τ) = τ^{p-1} g_{t₀}(τ) + (1-τ)^{p-1} h_{t₀}(τ)`. -/
noncomputable def ratioJ (p : ℝ) (hp : 2 < p) (t₀ τ : unitInterval) : ℝ :=
  (τ : ℝ) ^ (p - 1) * ratioG p hp t₀ τ + (1 - (τ : ℝ)) ^ (p - 1) * ratioH p hp t₀ τ

end PLaplace.Paper

end
