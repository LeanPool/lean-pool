/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Gauge
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Defect
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyQuantitiesMeasurableAux

/-!
# Measurability of the basic quantities of a copy

Source: Part V, Section 3.2 ("Measurability of a parametrized walk is understood in the following
standard Borel coding …"),
Part V, Section 4.3 (measurable translation-covariant optimizers) and Part V, Section 4.3 ("A
supremum of a signed same-road cost on a closed occurrence window is
measurable"). For every copy `c`, level `t` and integer `i`, the following are measurable functions
of the world: the first cut
`copyCut π c · t`, the potential `(occurrencePotential … (copyCut π c · t)).toReal` at it, the
marked gauge `markedGauge π c · i`, the
period slope `periodSlope π c · i` and the period defect `occurrenceDefect … (copyCut π c · i)
(copyCut π c · (i + 1))`.
Proof: `AdmissibleRoad.measurable_rule` and the mixing map `mixConfig` are measurable; `{c | sInf{u
| t ≤ c u} < a} =
⋃_{q ∈ ℚ, q < a} {c | t ≤ c q}` for monotone clocks; the potential is a countable supremum of
measurable functions of the weights; `centeredCond` is
measurable by Fubini (`mergeWorld_measurePreserving`). Used to show that the majorants of
`costBounds` and `gaugeTail` are measurable.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The first cuts, potentials, gauges, slopes and defects of a copy are measurable (Part V,
Sections 3.2 and 4.3).
-/
theorem copyQuantities_measurable
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0)
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (n : ℕ+) (π : RoadPair P g n) {Λ : Type}
    (c : RoadCopy Λ) (t : ℝ) (i : ℤ) :
    letI := worldMeasurableSpace π.U Λ
    Measurable (fun x : World π.U Λ => copyCut π c x t) ∧
    Measurable (fun x : World π.U Λ => (occurrencePotential f.h n x.1 (copyWalk π c x) (copyCut π c
      x t)).toReal) ∧
    Measurable (fun x : World π.U Λ => markedGauge π c x i) ∧
    Measurable (fun x : World π.U Λ => periodSlope π c x i) ∧
    Measurable (fun x : World π.U Λ =>
      occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x i) (copyCut π c x (i + 1))) := by
  -- The distributional hypotheses are unnecessary for these pointwise measurable maps.
  have _ := hPF
  have _ := hp
  have _ := hMoment
  have _ := hAtom
  have _ := hμ
  let _ := worldMeasurableSpace π.U Λ
  have hR := copyMeasurable_walk π c
  have hcut (s : ℝ) : Measurable (fun x : World π.U Λ => copyCut π c x s) :=
    Roads.measurable_cutParameter hR s
  have hpot (s : ℝ) := copyMeasurable_occurrencePotential f.h n measurable_fst hR (hcut s)
  have hfwd (k : ℤ) (j : ℕ) :
      Measurable (fun x : World π.U Λ => copyForward π c x k j) :=
    copyMeasurable_forward f.h n measurable_fst hR (hcut k) (hcut (k + j))
  have hgauge (k : ℤ) : Measurable (fun x : World π.U Λ => markedGauge π c x k) :=
    measurable_const.sub (copyMeasurable_centered π (gaugeWindow g n c k) (hfwd k 100))
  refine ⟨hcut t, hpot t, hgauge i, ?_, ?_⟩
  · exact ((hfwd i 1).sub (hgauge (i + 1))).add (hgauge i)
  · exact ((copyMeasurable_forward f.h n measurable_fst hR (hcut i) (hcut (i + 1))).sub
      (hpot (i + 1))).add (hpot i)

end AhlbergHoffman.Strict.Improvement
