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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Cap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingCostAbsMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockTranslation
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.FirstSumMeanAux

/-!
# The mean of the first sum of the comparison (Part V, Section 9.4)

Source: Part V, Section 9.4 ("For every fixed `M, φ`, the mean of the first sum in
(block:comparison) is `b E_φ w_M(Z_0)`. Start with the deterministic interval `[m b, (m+1) b)`,
remove its prefix up to `t_m`, and add the prefix up to
`t_{m+1}` of the next interval. These two bounded prefix sums have the same law by translation
through `bA`."). Part of `blockPrice_mean`. For `n` large, a phase `a σ`, every `L`, block `m`, `Q,
M ≥ 0`:
`E_φ ∑_{i ∈ [t_m, t_{m+1})} w_M(Z_i) = b E_φ w_M(Z_0)` (`w_M = capClip Q M`; bounded, hence
integrable once measurable, `crossingCost_abs_mean`).
Proof: `[t_m, t_{m+1}) = [m b, (m+1) b) ∖ [m b, t_m) ⊔ [(m+1) b, t_{m+1})` (as `m b ≤ t_m ≤ m b + a₁
< (m+1) b ≤ t_{m+1}`); `E w_M(Z_i)` does not depend on `i` (`blockTranslation` (a)); the two prefix
sums
`∑_{[m b, t_m)}` and `∑_{[(m+1) b, t_{m+1})}` are carried into each other by the measure preserving
translation of `blockTranslation` (b) with `k = 1` (`Z_{i+b}(x) = Z_i(Tx)`, hence `endSum`,
`selectedEnd (m+1) x = selectedEnd m (T x) + b`), so they have the same mean.
Uniform over the initial direction neighborhoods (Part V, Section 9.2) through the measurability in
`crossingCost_abs_mean`. Uses `crossingCost_abs_mean` and `blockTranslation`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The mean of the first sum of the comparison is `b E w_M(Z_0)` (Part V, Section 9.4). -/
theorem firstSum_mean
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ q_s : ℕ, q_s % 8000 = 1 → 8000 / (q_s : ℝ) < 1 / 10 →
      ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) → NearFaceEndpoints δ₀ g →
        ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ L a : ℕ, a < q_s →
          ∀ (Q M : ℝ), 0 ≤ Q → 0 ≤ M → ∀ m : ℤ,
            letI := worldMeasurableSpace π.U BlockLabel
            ∫ x, ∑ i ∈ Finset.Ico (selectedEnd π L ((a : ℝ) * rowSpacing g) m x) (selectedEnd π L
              ((a : ℝ) * rowSpacing g) (m + 1) x),
                capClip Q M (crossingCost π L ((a : ℝ) * rowSpacing g) i x) ∂(worldLaw P π.U
                  BlockLabel) =
              (blockLength L : ℝ) * ∫ x, capClip Q M (crossingCost π L ((a : ℝ) * rowSpacing g) 0
                x) ∂(worldLaw P π.U BlockLabel) := by
  obtain ⟨δ₁, hδ₁, h803⟩ := crossingCost_abs_mean P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨δ₁, hδ₁, fun q_s hq hs g hg hnear => ?_⟩
  obtain ⟨C₀, -, h803'⟩ := h803 q_s hq hs
  obtain ⟨N₁, q₁, h1⟩ := h803' g hg hnear
  obtain ⟨N₂, q₂, h2⟩ := blockTranslation P F hPF p hp hMoment hAtom μ hμ f g q_s hq hg
  refine ⟨N₁ ⊔ N₂, q₁ * q₂, fun n hn hqn π L a ha Q M hQ hM m => ?_⟩
  have hn₁ : N₁ ≤ n := le_trans le_sup_left hn
  have hn₂ : N₂ ≤ n := le_trans le_sup_right hn
  rw [PNat.mul_coe] at hqn
  have hq₁ : (q₁ : ℕ) ∣ (n : ℕ) := (dvd_mul_right _ _).trans hqn
  have hq₂ : (q₂ : ℕ) ∣ (n : ℕ) := (dvd_mul_left _ _).trans hqn
  obtain ⟨h2a, h2b⟩ := h2 n hn₂ hq₂ π L a ha
  exact FirstSumMeanAux.firstSum_mean_of_translation π L _ m hQ hM
    (fun j => (h1 n hn₁ hq₁ π L a ha j).1) h2a (h2b 1)

end AhlbergHoffman.Strict.Improvement
