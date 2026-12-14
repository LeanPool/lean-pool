/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PriceDifferenceSmallAuxFinal

/-!
# Separation of corrected row prices

Source: Part V, Section 9.1. For `s` small, `n` large and every pair, phase `φ ∈ Φ` and column `j`,
the two unnormalized
corrected row prices `L_- = rowPrice … false`, `L_+ = rowPrice … true` satisfy `P_φ(|L_+ - L_-| ≤
16) ≤ 1/4`. The event is
written with `EReal.toReal` (the null events where a node is missing are the only ones where
`toReal` is junk; they are
null by `primaryNode_spec`, and `link` is finite almost surely, `link_negPart_mean` through
`completionWorld_law`).
Proof (Part V, Section 9.1): condition off the bonds of the strip `S` (`stripLongWord`, with the
walls, `G` and the upper
band disjoint from `S` and `S` inside the physical band `|ξ₂| ≤ 3s/5`; the exterior, the endpoint
records, their gauges and
`L_+` are fixed; by `prepare_law` and `completionWorld_law` the bonds of `S` are iid of the law `F`
independent of the
exterior); `L_-` is then `min_w (c_w + ∑_{i ∈ S} mult_w(i) τ_i)` over finitely many labeled simple
words (Part V, Section 4.3), and
`f = min(2a + Δ, (L_+ + a - L_-)₊)` with `a = 16`; `minAffine_replacement`,
`resampling_variance_bound`, `stripLongWord`, `completionWorld_law`, `primaryNode_spec`,
`link_lt_top`, `link_negPart_mean`, `prepare_law`, `prepare_tracking` gives monotonicity and the
saving `Δ`
for each of the `k₀ = ⌊c₁ n⌋` indicated high bonds of a minimizer outside the path-count exception
(the exception, a deficient simple word of at least `c n` edges contained in `S`, has probability at
most `C n² e^{-c' n}` by
`measure_longPaths_fewHigh_le` summed over the `O(s n² + n)` starting vertices, and is independent
of the
exterior); `resampling_variance_bound` bounds the sum of the single replacements by
`(32 + Δ) √((p_H + p_H²/p_L)|S|)`; hence
`P_φ(|L_+ - L_-| ≤ 16) ≤ C n² e^{-c' n} + (32 + Δ) √((p_H + p_H²/p_L) |S|) / (Δ k₀)`, which is `≤
1/4` for `s < s₀` and `n` large
since `|S| ≤ C(s n² + n)`, `k₀ ≍ n`.
Constants: `s₀` and the neighborhood `δ₀` are uniform before `q_s` (uniform constants `p_H, p_L, Δ,
c₁, C`); `N` may depend on
`s`. No hypothesis on `β`. Uses: `minAffine_replacement`, `resampling_variance_bound`,
`stripLongWord`, `completionWorld_law`, `primaryNode_spec`, `link_lt_top`, `link_negPart_mean`,
`prepare_law`, `prepare_tracking`, `measure_longPaths_fewHigh_le`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The two corrected row prices differ by at most `16` with probability at most `1/4` (Part V,
Section 9.1). Uniform over the initial direction neighborhoods (Part V, Section 9.1).
-/
theorem priceDifference_small
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ q_s : ℕ, q_s % 8000 = 1 → ∀ g : RoadGeometry f,
      (g.s : ℝ) = 8000 / (q_s : ℝ) → (g.s : ℝ) < s₀ → (g.s : ℝ) < 1 / 10 →
      NearFaceEndpoints δ₀ g →
      ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ L a : ℕ, a < q_s →
        ∀ j : ℤ,
          letI := worldMeasurableSpace π.U BlockLabel
          worldLaw P π.U BlockLabel
            {x | |(rowPrice π L ((a : ℝ) * rowSpacing g) j true x).toReal -
                (rowPrice π L ((a : ℝ) * rowSpacing g) j false x).toReal| ≤ 16} ≤ (1 / 4 : ℝ≥0∞) :=
                  by
  exact PriceDifferenceSmallAux.priceDifference_small_aux P F hPF p hp hMoment hAtom μ hμ f

end AhlbergHoffman.Strict.Improvement
