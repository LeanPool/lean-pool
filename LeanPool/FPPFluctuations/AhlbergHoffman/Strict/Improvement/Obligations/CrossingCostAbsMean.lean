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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingCostAbsMeanAuxMain

/-!
# Mean absolute value of the normalized crossing cost (Part V, Section 9.1)

Source: Part V, Section 9.1: `sup_{φ,j} E_φ |Z_j| ≤ C₀`, `Z_j = β⁻¹ min(B_j, L_-, L_+)`
(`crossingCost`), with `C₀` uniform
in the phase `φ ∈ Φ`, the column `j`, the scale `n` (large), the pair `π` and in `s`.
Proof (Part V, Section 9.1): the positive part of `Z_j` is at most `B_j⁺/β`; along `G` in its own
labels use Part V, (4.8)
(`gauge_interpolation`, `periodSlope_mean`), at the two switches to wall labels use `costBounds`
(Part V,
Lemma 4.3); for the negative part also use `link_negPart_mean` (Part V, (8.3)) and
`rowPrice_sub_link`
on both rows. The identification of the world: `completionWorld_law`.
Included: measurability of `Z_j` (the minimum of three measurable prices; the measurable translation
covariant optimizers
of Part V, Section 4.3) so that the lower integral is the mean; `toReal` sends the null values `⊤`,
`⊥` to `0` (see `crossingCost`;
null by `primaryNode_spec`, `link_lt_top`, `link_negPart_mean`). `crossingCost` does not read `L` in
the primary completion, so `L` is arbitrary. No
hypothesis on `β` (`β ≥ 1` always, `periodMean_nonneg`).
Constants uniform before `s`: the constant of `link_negPart_mean` is needed uniformly in small `s`
and in the direction neighborhood `δ₀`
(Part V, Section 8.1 claims this; `link_negPart_mean` fixes `q_s` first).
`C₀` is chosen after `q_s` (it depends on `s` through the constants of `link_negPart_mean`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The normalized primary crossing cost `Z_j` is measurable with mean absolute value at most `C₀`
(Part V, Section 9.1). Uniform over the initial direction neighborhoods (Part V, Sections 8.1 and
9.1).
-/
theorem crossingCost_abs_mean
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ q_s : ℕ, q_s % 8000 = 1 → 8000 / (q_s : ℝ) < 1 / 10 →
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) →
      NearFaceEndpoints δ₀ g →
      ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ L a : ℕ, a < q_s →
        ∀ j : ℤ,
          letI := worldMeasurableSpace π.U BlockLabel
          Measurable (crossingCost π L ((a : ℝ) * rowSpacing g) j) ∧
          ∫⁻ x, ENNReal.ofReal |crossingCost π L ((a : ℝ) * rowSpacing g) j x|
            ∂(worldLaw P π.U BlockLabel) ≤ ENNReal.ofReal C₀ := by
  exact CrossingCostAbsMeanAux.crossingCostAbsMean_main P F hPF p hp hMoment hAtom μ hμ f

end AhlbergHoffman.Strict.Improvement
