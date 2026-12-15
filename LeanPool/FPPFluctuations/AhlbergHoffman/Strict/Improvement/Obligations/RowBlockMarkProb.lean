/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.RowBlockMarkProbAux

/-!
# Chebyshev for a block average

Source: Part V, Section 6.3 ("This average has mean exactly `mBar`. Each column can share inputs
with
only a fixed number of other
columns, so its block sum has variance at most `C b B²`. Chebyshev bounds the mark probability by
`p_b = C B²/(b t²)`.").
Generic probability on one row. Columns `W i` (`i ∈ ℤ`) are bounded by `B`, the columns at distance
`≥ c` are independent (for the
application `c = ⌊2l/d₀⌋ + 1`: the input sets within `l` of `(i d, k σ)` and of `(i' d, k σ)` are
disjoint when `|i - i'| d₀ > 2 l`),
and the means in every `q` consecutive columns sum to `q mBar`. For a block of `b` consecutive
columns, `q ∣ b`, the average has mean `mBar`
and the block sum has variance `≤ b (2c - 1) B²` (at most `2c - 1` correlated columns per column,
covariances `≤ B²`), so
`ℙ(|avg - mBar| > t) ≤ 2 c B² / (b t²)`. (For `c = 0` the columns are almost surely constant and the
event is empty.)
Used by `row_concentration`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Chebyshev for the average of a block of `b` columns (Part V, Section 6.3). -/
theorem row_block_mark_prob.{v} (c : ℕ) (B : ℝ) (_hB : 0 ≤ B) (q b : ℕ) (_hq : 0 < q) (hb : 0 < b)
  (hqb : q ∣ b)
    (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℤ → Ω → ℝ) (hW : ∀ i, Measurable (W i)) (hbd : ∀ i ω, |W i ω| ≤ B)
    (hind : ∀ i i' : ℤ, (c : ℤ) ≤ |i - i'| → IndepFun (W i) (W i') P)
    (mbar : ℝ)
    (hmean : ∀ i₀ : ℤ, (∑ i ∈ Finset.Ico i₀ (i₀ + (q : ℤ)), ∫ ω, W i ω ∂P) = (q : ℝ) * mbar)
    (a : ℤ) (t : ℝ) (ht : 0 < t) :
    P {ω | t < |(∑ i ∈ Finset.Ico a (a + (b : ℤ)), W i ω) / (b : ℝ) - mbar|} ≤
      ENNReal.ofReal (2 * (c : ℝ) * B ^ 2 / ((b : ℝ) * t ^ 2)) := by
  exact RowBlockMarkProbAux.block_mark_prob_le hW hbd hind hb hqb hmean a ht

end AhlbergHoffman.Strict.Improvement
