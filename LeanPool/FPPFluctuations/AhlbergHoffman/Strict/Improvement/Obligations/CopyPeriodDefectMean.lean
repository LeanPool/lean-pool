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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyPeriodDefectMeanAuxMain

/-!
# The mean period defect of a prepared copy

Source: Part V, Lemma 3.3 and (3.7), applied to a prepared translated copy (Part V, Section 3.2:
"Formula
(3.3) applies to the prepared road in the physical product"; Part V, Definition 3.2 translated
copies). For every complete period of a
prepared copy in a world, the mean defect equals the actual mean period excess of the copied road.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The mean defect of each complete period of a prepared copy is the copied road's mean period
excess (Part V, (3.7)).
-/
theorem copyPeriodDefect_mean
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (n : ℕ+) (π : RoadPair P g n) {Λ : Type}
    (c : RoadCopy Λ) (i : ℤ) :
    letI := worldMeasurableSpace π.U Λ
    ∫ x, occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x i) (copyCut π c x (i + 1))
        ∂(worldLaw P π.U Λ) =
      if c.isB then periodMean f.h π.roadB else periodMean f.h π.roadA := by
  have hlaw := prepare_law P F hPF p hp hMoment hAtom μ hμ f g n π c
  have htrack := prepare_tracking P F hPF p hp hMoment hAtom μ hμ f g n π c
  have hpot := (potential_integrable P F hPF p hp hMoment hAtom μ hμ f n).1
  have hqin := CopyPeriodDefectMeanAux.measurePreserving_copyInput hPF π c hlaw
  obtain ⟨b, s, l⟩ := c
  cases b
  · rw [CopyPeriodDefectMeanAux.integral_defect_eq hPF π ⟨false, s, l⟩ π.roadA (fun x =>
    rfl) hqin htrack hpot i]
    simp only [periodMean, CopyPeriodDefectMeanAux.periodExcess_zero]
    rfl
  · rw [CopyPeriodDefectMeanAux.integral_defect_eq hPF π ⟨true, s, l⟩ π.roadB (fun x =>
    rfl) hqin htrack hpot i]
    simp only [periodMean, CopyPeriodDefectMeanAux.periodExcess_zero]
    rfl

end AhlbergHoffman.Strict.Improvement
