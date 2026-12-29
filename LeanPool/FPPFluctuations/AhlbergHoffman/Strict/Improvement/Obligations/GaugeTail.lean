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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Network
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GaugeTailAux

/-!
# The tail bound for the gauges (Lemma 4.4, `found:lem-gauge-tail`)

Source: Part V, Lemma 4.4 and Section 4.3. In the setting of `costBounds` (at most `m` copies,
windows of length at most `L` within
`ρ` of a deterministic centre `o`) there is a nonnegative local random variable `V` with
`E V ≤ C (β + n^ξ)`, `ξ = 9/10` (Proposition 2.4), which bounds almost surely the absolute gauges
`|ψ_c(u)|` at all
occurrences in the windows and the absolute raw signed costs `|Q(u,u')|` between any two occurrences
of one copy in its
window. The gauges are those of the Core: `markedGauge` contains the offset `m_{d}` with the common
reference `m_A = 0`
(`anchorOffset π false = 0`).
The proof is an assembly of auxiliary lemmas. Take the box `{|z_i - n o_i| ≤ C₁ n}` with `C₁` at
least the larger of the thresholds of
`windowInBox` (windows `[lo - 1, hi + 1]`) and `windowAux'_mean`. Let `A'` be the auxiliary sum with
the lower deficit `K` of `windowRaw_le_aux`:
it is measurable (`copyQuantities_measurable` and `deficit_measurable`), has `∫⁻ A' ≤ C (β + n^ξ)`
(`windowAux'_mean`, which uses `metric_lowerDeficit_mean`, `anchorOffset_bound`,
`networkComparison`, `centeredCond_L1`), and majorizes almost surely the family of `|gaugeAt|` and
`|signedExcess|` indexed by offsets from the first cut, since the window is in the box
almost surely (`windowInBox`) and `windowRaw_le_aux` applies. The family is almost surely unchanged
under resampling outside `I = {‖abCoord ((1/n) y - o)‖ ≤ ρ + 60}` (`windowQuantities_local`). Apply
`localMajorant_of_le` to obtain `V`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Linear-scale tail bound: a local variable with mean `O(β + n^{9/10})` bounds gauges and raw
signed costs in windows
(Part V, Lemma 4.4 and Section 4.3). Uniform over the initial direction neighborhoods (Part V,
  Sections 3.2, 4 and 7); the locality radius `R` is also uniform in `s` (Part V, Sections 7 and
  9.2), the
constant `C` may depend on `s` (`C_s`, Part V, Section 4.3). -/
theorem gaugeTail
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (m : ℕ) (L ρ : ℝ), ∃ R : ℝ, 0 < R ∧ ∀ s : ℚ, ∃ C : ℝ, 0 < C ∧
    ∀ g : RoadGeometry f, g.s = s → NearFaceEndpoints δ₀ g →
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ∀ π : RoadPair P g n, ∀ {Λ : Type}
      (S : Finset (RoadCopy Λ)) (o : Plane) (lo hi : RoadCopy Λ → ℝ),
      S.card ≤ m →
      (∀ c ∈ S, hi c - lo c ≤ L ∧
        ∀ t ∈ Icc (lo c) (hi c), ‖abCoord g (copyNominal g n c t - o)‖ ≤ ρ) →
      letI := worldMeasurableSpace π.U Λ
      ∃ V : World π.U Λ → ℝ≥0∞, Measurable V ∧
        (∀ x y, V (mergeWorld {y : Plane | ‖abCoord g ((1 / (n : ℝ)) • y - o)‖ ≤ R} x y) = V x) ∧
        ∫⁻ x, V x ∂(worldLaw P π.U Λ) ≤
          ENNReal.ofReal (C * (π.value + (n : ℝ) ^ (9 / 10 : ℝ))) ∧
        ∀ᵐ x ∂(worldLaw P π.U Λ),
          (∀ c ∈ S, ∀ u : ℝ,
            lo c ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi c →
            ENNReal.ofReal |gaugeAt π c x u| ≤ V x) ∧
          (∀ c ∈ S, ∀ u u' : ℝ,
            lo c ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi c →
            lo c ≤ (copyWalk π c x).val.2 u' → (copyWalk π c x).val.2 u' ≤ hi c →
            ENNReal.ofReal |signedExcess f.h n x.1 (copyWalk π c x) u u'| ≤ V x) := by
  exact GaugeTailAux.gaugeTail_main P F hPF p hp hMoment hAtom μ hμ f

end AhlbergHoffman.Strict.Improvement
