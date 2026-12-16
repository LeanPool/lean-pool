/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.List.Count
public import Mathlib.Data.Int.Interval
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.RowBlockDiscrepancyAux

/-!
# Pathwise block decomposition

Source: Part V, Section 6.3 ("A constant unmarked block has discrepancy at most `b t`. Every other
block costs at most `2Bb`. At
most `δ₀ N` blocks have an internal change of row. Consequently the expected supremum in Part V,
(6.8) is at most
`t N + 2 B b C (D+1) √p_b + 2B(b δ₀ N + b + η₀ N)`. The last two allowances cover the remainder and
arbitrary omissions.").
Deterministic. Real numbers `w i k`, `|w i k| ≤ B`, `|mBar| ≤ B`, `t ≥ 0`, block length `b`, `D =
⌊N/b⌋` full blocks of columns
`v b, …, v b + b - 1`. The mark of the recorded site `(v, k (v b))` is `t < |average of w (·) (k (v
b)) over the block - mBar|`. For a row list
`k` with variation `|k 0| + ∑ |k i - k (i-1)| ≤ δ N` and an omitted set `O ⊆ {0..N-1}` with `|O| ≤ η
N`:
`|∑_{i ∉ O} (w i (k i) - mBar)| ≤ t N + 2 B b M + 2B(b δ N + b + η N)`, with `M` the number of
marked
recorded sites.
Proof: unmarked blocks on a constant row contribute `≤ b t + 2B |O ∩ block|`, marked blocks and
blocks with an internal
change `≤ 2 B b` each (changes `≤ δ N`: each contributes a distinct unit of variation), the
remainder `< b` columns `≤ 2 B b`.
Used by `row_concentration`.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement

/-- Pathwise discrepancy bound in terms of the number of marked recorded sites (Part V, Section
6.3).
-/
theorem row_block_discrepancy (B t mbar δ η : ℝ) (hB : 0 ≤ B) (ht : 0 ≤ t) (hm : |mbar| ≤ B)
    (b N : ℕ) (hb : 0 < b) (w : ℤ → ℤ → ℝ) (hw : ∀ i k, |w i k| ≤ B)
    (k : ℕ → ℤ) (O : Finset ℕ) (hO : O ⊆ Finset.range N)
    (hvar : ((|k 0| + ∑ i ∈ Finset.Ico 1 N, |k i - k (i - 1)| : ℤ) : ℝ) ≤ δ * N)
    (hcard : (O.card : ℝ) ≤ η * N) :
    |∑ i ∈ Finset.range N \ O, (w (i : ℤ) (k i) - mbar)| ≤
      t * N + 2 * B * b *
        (((List.range (N / b)).filter fun v : ℕ =>
            t < |(∑ i ∈ Finset.Ico ((v : ℤ) * b) ((v : ℤ) * b + b), w i (k (v * b))) / (b : ℝ) -
              mbar|).length : ℝ) +
      2 * B * ((b : ℝ) * δ * N + b + η * N) := by
  exact RowBlockDiscrepancyAux.main_bound B t mbar δ η hB ht hm b N hb w hw k O hO hvar hcard

end AhlbergHoffman.Strict.Improvement
