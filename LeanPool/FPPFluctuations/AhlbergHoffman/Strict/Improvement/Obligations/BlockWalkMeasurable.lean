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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkMeasurableAuxMain

/-!
# Measurability of the block walks

Source: Part V, Section 4.3 ("Their order, using relative step sequences and occurrence indices,
gives a measurable translation-covariant optimizer") and Part V, Section 3.2 (measurability of
parametrized walks). Ingredient of the field
`measurable_rule` of the output road (`blockRoadA`). For `L ≥ L₀`, `n` large, at a phase `a σ` and
every block `m`: the selected end `t_m` and the block walk `blockWalk π L φ m`
(valued in the countable type `Option AnyWalk`, with the discrete `σ`-algebra) are measurable
functions of the master world.
Proof: `blockWalk` is a function of the finitely many data: the nodes (`crossingVertex`: `sInf` of
integer sets defined by measurable conditions on the walks), the minimizers
(`crossingMinimizer`: a first minimizer over a countable set of `ℝ`-valued measurable costs
`linkCost`, `walkCode` a fixed order), the occurrence segments and the comparisons of the prices;
measurability of the gauges
(`markedGauge`: `condMean` is a measurable product integral), of `link`, `crossingCost`, `offerCost`
(the measurability conjuncts of `crossingCost_abs_mean` and `offerTail`), and of the roads' walks
(`measurable_rule`).
Uniform over the initial direction neighborhoods (Part V, Section 9.2). Uses `phasesLocality`
(measurability of `link`) and `crossingMinimizer_spec`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The selected ends and the block walks are measurable (Part V, Sections 3.2 and 4.3). -/
theorem blockWalk_measurable
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ q_s : ℕ, q_s % 8000 = 1 → 8000 / (q_s : ℝ) < 1 / 10 →
      ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) → NearFaceEndpoints δ₀ g →
        ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ a : ℕ, a < q_s →
          letI := worldMeasurableSpace π.U BlockLabel
          letI : MeasurableSpace (Option AnyWalk) := ⊤
          ∀ m : ℤ, Measurable (selectedEnd π L ((a : ℝ) * rowSpacing g) m) ∧ Measurable (blockWalk
            π L ((a : ℝ) * rowSpacing g) m) := by
  have _ := hp
  have _ := hMoment
  have _ := hAtom
  have _ := hμ
  refine ⟨1, one_pos, 10, le_rfl, fun L _ q_s _ _ g _ _ => ⟨1, 1, fun n _ _ π a _ => ?_⟩⟩
  exact fun m => ⟨BlockWalkMeasurableAux.measurable_selectedEnd hPF π L _ m,
    BlockWalkMeasurableAux.measurable_blockWalk hPF π L _ m⟩

end AhlbergHoffman.Strict.Improvement
