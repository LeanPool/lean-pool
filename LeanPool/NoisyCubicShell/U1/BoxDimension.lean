/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.CoveringNumbers

/-! # Upper box dimension -/

@[expose] public section

namespace U1.N5

open scoped NNReal ENNReal

noncomputable section

/-- Upper box dimension, in its polynomial-covering formulation. It is the infimum of
the nonnegative exponents d for which the number of closed balls of radius r needed
to cover the set is O(r^(-d)) as r tends to zero through positive values. For nonempty
compact sets this is the usual upper limit of log N(r) / log (1/r). -/
def upperBoxDimension (A : Set ℝ) : ℝ≥0∞ :=
  ⨅ (d : ℝ≥0) (_ :
    ∃ K : ℝ,
      0 < K ∧
        ∃ r₀ : ℝ≥0,
          0 < r₀ ∧
            ∀ r : ℝ≥0,
              0 < r →
                r ≤ r₀ →
                  ∃ N : ℕ,
                    Metric.externalCoveringNumber r A ≤ (N : ℕ∞) ∧
                      (N : ℝ) ≤ K * (r : ℝ) ^ (-(d : ℝ))),
    (d : ℝ≥0∞)

end
end U1.N5
