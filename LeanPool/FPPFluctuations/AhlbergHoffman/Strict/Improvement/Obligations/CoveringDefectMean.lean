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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Defect
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrepareLaw
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrepareTracking
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PotentialIntegrable
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CoveringDefectPathwise
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyPeriodDefectMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CoveringDefectMeanAux

/-!
# The mean of the covering defect (expected sum over a deterministic set of periods)

Source: Part V, Section 3.2: "For a deterministic set of `M`
covering periods, the expected sum is at most `Mβ`; this bounds all selected subintervals inside
that covering
window simultaneously." The supremum over all forward subintervals of the deterministic window `[i₀,
i₁)` of a
prepared copy is taken inside the expectation (in `[0, ∞]`, so it is exact).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The expected supremum of the defects of all forward subintervals inside `M = i₁ - i₀`
deterministic covering
periods is at most `M β_act ≤ M β` (Part V, Section 3.2). -/
theorem coveringDefect_mean
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (n : ℕ+) (π : RoadPair P g n) {Λ : Type}
    (c : RoadCopy Λ) (i₀ i₁ : ℤ) (hi : i₀ ≤ i₁) :
    letI := worldMeasurableSpace π.U Λ
    ∫⁻ x, ⨆ (a : ℝ) (b : ℝ) (_ : copyCut π c x i₀ ≤ a ∧ a ≤ b ∧ b ≤ copyCut π c x i₁),
        ENNReal.ofReal (occurrenceDefect f.h n x.1 (copyWalk π c x) a b) ∂(worldLaw P π.U Λ) ≤
      ENNReal.ofReal (((i₁ - i₀ : ℤ) : ℝ) * (π.value - 1)) := by
  have hlaw := prepare_law P F hPF p hp hMoment hAtom μ hμ f g n π c
  have htrack := prepare_tracking P F hPF p hp hMoment hAtom μ hμ f g n π c
  have hpot := (potential_integrable P F hPF p hp hMoment hAtom μ hμ f n).1
  have hqin := CopyPeriodDefectMeanAux.measurePreserving_copyInput hPF π c hlaw
  have hpath := coveringDefect_pathwise P F hPF p hp hMoment hAtom μ hμ f n
  have hmean := copyPeriodDefect_mean P F hPF p hp hMoment hAtom μ hμ f g n π c
  have hval : ((i₁ - i₀ : ℤ) : ℝ) * (π.value - 1) =
      ((i₁ - i₀ : ℤ) : ℝ) * max (periodMean f.h π.roadA) (periodMean f.h π.roadB) := by
    simp only [RoadPair.value, add_sub_cancel_left]
  rw [hval]
  obtain ⟨b, s, l⟩ := c
  cases b
  · refine le_trans (CoveringDefectMeanAux.covering_mean_le hPF π ⟨false, s, l⟩ π.roadA (fun x =>
  rfl) hqin htrack
      hpot hpath (periodMean f.h π.roadA) (fun i => by simpa using hmean i) i₀ i₁ hi) ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (by exact_mod_cast sub_nonneg.2 hi))
  · refine le_trans (CoveringDefectMeanAux.covering_mean_le hPF π ⟨true, s, l⟩ π.roadB (fun x =>
  rfl) hqin htrack
      hpot hpath (periodMean f.h π.roadB) (fun i => by simpa using hmean i) i₀ i₁ hi) ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_right _ _)
      (by exact_mod_cast sub_nonneg.2 hi))

end AhlbergHoffman.Strict.Improvement
