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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Cap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockPriceMeanAux

/-!
# The mean of the block price

Source: Part V, Section 9.4: `b⁻¹ Ē V_m ≤ C₁ s + ζ + C_{b,1}/T + C_{b,2}(1 + Q)/J - 4/β`, `V_m =
blockPrice`, `b = 24 L`.
Quantifier structure (the paper's order; copying `primarySaving` and `oneCap`): the face; `L₀` (the
structural
`L`, "large enough for the longitudinal input bounds", Part V, Section 9.2); the constants uniform
before `s` and independent of `L`:
the direction neighborhood `δ₀`, `C₁`, the threshold `s₀` of `priceDifference_small`, `T₀`; then,
for every `L ≥ L₀`, the constants `C_{b,1}, C_{b,2}`
indexed by `b` ("can be bounded before `s` is chosen", Part V, Section 9.4); then the phase cycle `s
= 8000/q_s < min(s₀, 1/10)`; `Q₀`, every
`Q ≥ Q₀`, `ζ ∈ (0, 1]`, `T_min`, `T ≥ max(T_min, T₀)`, `J ≥ 1`, the tolerance `δ ≤ δ₀`; every
geometry of the cycle within `δ` of
the face (either orientation: the other is the statement for `π.swap` on `geometrySwap g`), every
`B` with `B n / n → 0`; then `N, q`,
every pair with `β ≤ B n`, every block `m`.
Conclusions: `V_m` integrable at every phase `a σ` and the displayed inequality for the phase
average.
Assembly. For each dyadic cutoff `M_h = 2^h T ≥ T`, `0 ≤ h < J`, `cutoffComparison_mean` (which
packages `blockComparison`, `firstSum_mean` and
`middleTerm_bound`; `endTail`, `offerTail`, `offerIndependence`, `crossingCost_abs_mean`,
`blockTranslation` enter through them) gives `Ē V_m ≤ b Ē w_{M_h}(Z_0) + C_b/T + [1 + (b + a₁) Q]
M_h ∑_{i ∈ [m b, (m+1) b + a₁)} Ē P{Z_i > M_h}`. Average over `h`
with `J⁻¹`: `J⁻¹ ∑_h w_{M_h} = w` (`capWeight`), so the first terms give `b Ē w(Z_0) ≤ b (C₁ s + ζ -
4/β)` (`primarySaving`); the second is `C_b/T`; for the third `∑_h M_h 1{Z_i > M_h} ≤ 2 Z_i⁺`
(`geometricCutoffSum`), so it is at most `J⁻¹ [1 + (b + a₁) Q] 2 (b + a₁) C₀ ≤ C_{b,2}(1 + Q)/J`
(`crossingCost_abs_mean`). Divide by `b`: `C_{b,1} = C_b/b`. The same `V_m` occurs at every
cutoff (the physical rule chooses the cheaper whole path). Integrability: `blockPrice_integrable`.
(`offerPrice` rebases by `longShift`.) The constants `L₀`, `C₁`, `s₀` are chosen before `q_s`; `Q₀,
T₀, C_{b,1}, C_{b,2}` after `q_s`.
Uses `primarySaving`, `cutoffComparison_mean`, `geometricCutoffSum`, `crossingCost_abs_mean` and
`blockPrice_integrable`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The phase-averaged mean block price per crossing is at most `C₁ s + ζ + C_{b,1}/T +
C_{b,2}(1+Q)/J - 4/β`
(Part V, Section 9.4). Uniform over the initial direction neighborhoods (Part V, Sections 9.4 and
  9.5). -/
theorem blockPrice_mean
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∃ C₁ s₀ : ℝ, 0 ≤ C₁ ∧ 0 < s₀ ∧
      ∀ L : ℕ, L₀ ≤ L →
      ∀ q_s : ℕ, q_s % 8000 = 1 → 8000 / (q_s : ℝ) < s₀ → 8000 / (q_s : ℝ) < 1 / 10 →
      ∃ Q₀ T₀ C₁b C₂b : ℝ, 1 ≤ Q₀ ∧ 1 ≤ T₀ ∧ 0 ≤ C₁b ∧ 0 ≤ C₂b ∧ ∀ Q : ℝ, Q₀ ≤ Q → ∀ ζ : ℝ, 0 < ζ →
      ζ ≤ 1 →
        ∃ T_min : ℝ, 0 < T_min ∧ ∀ T : ℝ, max T_min T₀ ≤ T → ∀ J : ℕ, 1 ≤ J →
          ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) →
            NearFaceEndpoints δ g →
            ∀ B : ℕ+ → ℝ, Tendsto (fun n : ℕ+ => B n / (n : ℝ)) atTop (𝓝 0) →
              ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, π.value ≤ B n
              →
                ∀ m : ℤ,
                  letI := worldMeasurableSpace π.U BlockLabel
                  (∀ a : ℕ, a < q_s →
                    Integrable (blockPrice π L ((a : ℝ) * rowSpacing g) m) (worldLaw P π.U
                    BlockLabel)) ∧
                  ((blockLength L : ℝ)⁻¹ * ((1 / (q_s : ℝ)) * ∑ a ∈ Finset.range q_s,
                      ∫ x, blockPrice π L ((a : ℝ) * rowSpacing g) m x ∂(worldLaw P π.U BlockLabel))
                      ≤
                    C₁ * (g.s : ℝ) + ζ + C₁b / T + C₂b * (1 + Q) / (J : ℝ) - 4 / π.value) := by
  exact BlockPriceMeanAux.blockPrice_mean_main P F hPF p hp hMoment hAtom μ hμ f

end AhlbergHoffman.Strict.Improvement
