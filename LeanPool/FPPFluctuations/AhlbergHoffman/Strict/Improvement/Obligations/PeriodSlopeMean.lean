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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Gauge
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodSlopeMeanAux

/-!
# Mean corrected period cost

Source: Part V, Section 4.3 and (4.6). With `C_i = Q(i,i+1) - ψ_{i+1} + ψ_i = D(i,i+1) + [P(i+1) -
P(i)] - [ψ_{i+1} - ψ_i]`:
`E |C_i| ≤ C β`, uniformly in the scale, pair, copy and level. The defect term has mean at most `β -
1`
(`copyPeriodDefect_mean`, with `defect ≥ 0` from `coveringDefect_pathwise`) and the bracket is
`markedGauge_increment`, `coveringDefect_pathwise`, `copyPeriodDefect_mean`, `periodMean_nonneg` for
the same copy at levels `i`, `i + 1` (nominal separation `1`). The bound is an `L¹`
bound in lower-integral form, so no integrability clause is needed. Uses: `markedGauge_increment`,
`coveringDefect_pathwise`, `copyPeriodDefect_mean`, `periodMean_nonneg`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The expected absolute corrected period cost is `O(β)` ((4.6), Part V, (4.6)). Uniform over the
initial direction neighborhoods (Part V, Section 3.2) and in `s` (Part V, Section 8.1; the bound
holds since `g.s < 1/4` and the proof via
`markedGauge_increment` does not need it, and `costBounds`, `gaugeTail` need the bound for every
  `s`). -/
theorem periodSlope_mean
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ g : RoadGeometry f, NearFaceEndpoints δ₀ g →
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ∀ π : RoadPair P g n, ∀ {Λ : Type}
      (c : RoadCopy Λ) (i : ℤ),
      letI := worldMeasurableSpace π.U Λ
      ∫⁻ x, ENNReal.ofReal |periodSlope π c x i| ∂(worldLaw P π.U Λ) ≤
        ENNReal.ofReal (C * π.value) := by
  obtain ⟨δ, hδ, hbound⟩ := markedGauge_increment P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨C, hC, hbound⟩ := hbound 1
  refine ⟨δ, hδ, C + 1, by linarith only [hC], fun g hg => ?_⟩
  obtain ⟨N, hN⟩ := hbound g hg
  refine ⟨N, fun n hn π Λ c i => ?_⟩
  let := worldMeasurableSpace π.U Λ
  have herror := hN n hn π c c i (i + 1) (PeriodSlopeMeanAux.nominal_step c i)
  have hdef := PeriodSlopeMeanAux.defect_bound F hPF p hp hMoment hAtom hμ π c i
  have hA := periodMean_nonneg P F hPF p hp hMoment hAtom μ hμ f π.roadA
  have hvalue : 0 ≤ π.value - 1 := by
    simpa only [RoadPair.value, add_sub_cancel_left] using
      hA.trans (le_max_left (periodMean f.h π.roadA) (periodMean f.h π.roadB))
  let E := fun x => MarkedGaugeIncrementAux.error π c (i + 1) x -
    MarkedGaugeIncrementAux.error π c i x
  have heq (x : World π.U Λ) :
      periodSlope π c x i = PeriodSlopeMeanAux.defect π c i x - E x := by
    simp only [periodSlope, copyForward, PeriodSlopeMeanAux.defect, occurrenceDefect,
      E, MarkedGaugeIncrementAux.error, ExteriorProjectionAux.pot, Nat.cast_one, Int.cast_add,
      Int.cast_one]
    ring
  have hE : Measurable E :=
    (MarkedGaugeIncrementAux.measurable_error π c (i + 1)).sub
      (MarkedGaugeIncrementAux.measurable_error π c i)
  have herror' : ∫⁻ x, ENNReal.ofReal |E x| ∂(worldLaw P π.U Λ) ≤
      ENNReal.ofReal (C * π.value) := by
    rw [← MarkedGaugeIncrementAux.distance_eq] at herror
    exact herror
  calc
    _ ≤ ∫⁻ x, (ENNReal.ofReal |E x| +
        ENNReal.ofReal |PeriodSlopeMeanAux.defect π c i x|) ∂(worldLaw P π.U Λ) := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [heq, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans_eq (add_comm _ _))
    _ = _ := lintegral_add_left (continuous_abs.measurable.comp hE).ennreal_ofReal _
    _ ≤ ENNReal.ofReal (C * π.value) + ENNReal.ofReal (π.value - 1) :=
      add_le_add herror' hdef
    _ = ENNReal.ofReal (C * π.value + (π.value - 1)) := by
      rw [ENNReal.ofReal_add (mul_nonneg hC.le (by linarith only [hvalue])) hvalue]
    _ ≤ ENNReal.ofReal ((C + 1) * π.value) :=
      ENNReal.ofReal_le_ofReal (by linarith only)

end AhlbergHoffman.Strict.Improvement
