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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Pair
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Defect
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PotentialIntegrable
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CoveringDefectPathwise
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodMeanNonnegAuxBasic

/-!
# The random-cut period identity (helper for `periodMean_nonneg`)

Source: Part V, Lemma 3.3 and Section 3.2 (Lemma 3.3). On the full event of
`coveringDefect_pathwise`, the defect of
the period between the first cuts at levels `0` and `1` is nonnegative. The period excess is the
defect plus the
increment of the potential between the two cuts. By covariance, the potential at the cut at level
`1` is the
potential at the cut at level `0` of the input shifted by a lattice vector (a measure preserving map
of the product
law), and the potential at a cut is integrable. Hence the mean excess equals the mean defect.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.PeriodMeanNonnegAux

variable {P : Measure Config} [IsProbabilityMeasure P] {n : ℕ+}
variable {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {r : ℝ} {U : PrivateField}

/-- The potential at the cut at level `1` is the potential at the cut at level `0` of the shifted
input.
-/
theorem ae_cutPotential_covariance (h : Plane →L[ℝ] ℝ) (R : AdmissibleRoad P n frame d r U)
    (z : ℤ × ℤ) (hz : toPlane z = (n : ℝ) • ((1 : ℝ) • d)) :
    letI := U.sampleMeasurable
    ∀ᵐ q ∂(P.prod (Measure.infinitePi U.law)),
      cutPotential h n R q 1 = cutPotential h n R (Roads.inputShift U z q) 0 := by
  let := U.sampleMeasurable
  filter_upwards [R.covariance] with q hq
  obtain ⟨k, hv, hc⟩ := hq 1 z (by simpa only [Int.cast_one] using hz)
  have hv' : ∀ j : ℤ, (R.rule q).val.1 (j + k) = (R.rule (Roads.inputShift U z q)).val.1 j + z := by
    simpa only [Roads.inputShift, Roads.privateShift, Shape.shift_apply] using hv
  have hc' : ∀ t : ℝ, (R.rule q).val.2 (t + k) = (R.rule (Roads.inputShift U z q)).val.2 t +
      (1 : ℤ) :=
    by
    simpa only [Roads.inputShift, Roads.privateShift, Shape.shift_apply] using hc
  have hcut := Roads.cutParameter_translate (p := R.rule q) (q := R.rule (Roads.inputShift U z q))
    (k : ℝ) ((1 : ℤ) : ℝ) hc' 0
  rw [zero_add, Int.cast_one] at hcut
  unfold cutPotential
  rw [hcut, occurrencePotential_reindex h n q.1 k z hv']
  simp only [Roads.inputShift, Shape.shift_apply]

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- The mean of the potential at the cut at level `1` equals its mean at the cut at level `0`. -/
theorem integral_cutPotential_one (h : Plane →L[ℝ] ℝ) (hPF : IsIIDWeights P F)
    (hint : ∀ x : ℤ × ℤ, ∫⁻ ω, potential h n ω x ∂P ≠ ∞)
    (R : AdmissibleRoad P n frame d r U) :
    letI := U.sampleMeasurable
    (∫ q, (cutPotential h n R q 1).toReal ∂(P.prod (Measure.infinitePi U.law))) =
      ∫ q, (cutPotential h n R q 0).toReal ∂(P.prod (Measure.infinitePi U.law)) := by
  let := U.sampleMeasurable
  obtain ⟨z, hz⟩ := R.period_lattice
  have hz' : toPlane z = (n : ℝ) • ((1 : ℝ) • d) := by rwa [one_smul]
  have hmps := Roads.measurePreserving_inputShift hPF U z
  have hi0 := integrable_cutPotential h hint R 0
  calc
    _ = ∫ q, (cutPotential h n R (Roads.inputShift U z q) 0).toReal
        ∂(P.prod (Measure.infinitePi U.law)) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_cutPotential_covariance h R z hz'] with q hq
      rw [hq]
    _ = _ := by
      have he := integral_map (μ := P.prod (Measure.infinitePi U.law))
        hmps.measurable.aemeasurable
        (f := fun q => (cutPotential h n R q 0).toReal)
        (by rw [hmps.map_eq]; exact hi0.aestronglyMeasurable)
      rw [hmps.map_eq] at he
      exact he.symm

/-- The period excess is the defect plus the increment of the potential between the two cuts. -/
theorem periodExcess_eq (h : Plane →L[ℝ] ℝ) (R : AdmissibleRoad P n frame d r U)
    (q : Config × (U.Index → U.Sample)) :
    periodExcess h n q.1 (R.rule q) 0 =
      occurrenceDefect h n q.1 (R.rule q) (cutParameter (R.rule q) 0) (cutParameter (R.rule q) 1) +
        (cutPotential h n R q 1).toReal - (cutPotential h n R q 0).toReal := by
  simp only [periodExcess, occurrenceDefect, cutPotential, Int.cast_zero, zero_add]
  ring

/-- The mean tilted period excess of an admissible road is nonnegative (Part V, (3.7)). -/
theorem main
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) {n : ℕ+} {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {r : ℝ}
    {U : PrivateField} (R : AdmissibleRoad P n frame d r U) :
    0 ≤ periodMean f.h R := by
  let := U.sampleMeasurable
  have := U.countable_index
  have (i : U.Index) := U.probability i
  have hint : ∀ x : ℤ × ℤ, ∫⁻ ω, potential f.h n ω x ∂P ≠ ∞ := fun x =>
    ((potential_integrable P F hPF p hp hMoment hAtom μ hμ f n).1 x).ne
  have hmp : MeasurePreserving Prod.fst (P.prod (Measure.infinitePi U.law)) P :=
    measurePreserving_fst
  have hD : ∀ᵐ q ∂(P.prod (Measure.infinitePi U.law)),
      0 ≤ occurrenceDefect f.h n q.1 (R.rule q) (cutParameter (R.rule q) 0)
        (cutParameter (R.rule q) 1) := by
    have h1 := coveringDefect_pathwise P F hPF p hp hMoment hAtom μ hμ f n
    filter_upwards [hmp.quasiMeasurePreserving.ae h1] with q hq
    exact (hq (R.rule q) 0 1 (cutParameter (R.rule q) 0) (cutParameter (R.rule q) 1)
      (by simp) (Roads.monotone_cutParameter _ zero_le_one) (by simp)).1
  have hA := integrable_cutPotential f.h hint R 0
  have hB := integrable_cutPotential f.h hint R 1
  unfold periodMean
  by_cases hQ : Integrable (fun q : Config × (U.Index → U.Sample) =>
      periodExcess f.h n q.1 (R.rule q) 0) (P.prod (Measure.infinitePi U.law))
  swap
  · rw [integral_undef hQ]
  have hEq : ∀ q : Config × (U.Index → U.Sample),
      occurrenceDefect f.h n q.1 (R.rule q) (cutParameter (R.rule q) 0) (cutParameter (R.rule q) 1)
        =
        periodExcess f.h n q.1 (R.rule q) 0 - (cutPotential f.h n R q 1).toReal +
          (cutPotential f.h n R q 0).toReal := fun q => by
    rw [periodExcess_eq]
    ring
  have h1 : (∫ q, occurrenceDefect f.h n q.1 (R.rule q) (cutParameter (R.rule q) 0)
      (cutParameter (R.rule q) 1) ∂(P.prod (Measure.infinitePi U.law))) =
      ∫ q, periodExcess f.h n q.1 (R.rule q) 0 ∂(P.prod (Measure.infinitePi U.law)) := by
    calc
      _ = ∫ q, (periodExcess f.h n q.1 (R.rule q) 0 - (cutPotential f.h n R q 1).toReal +
          (cutPotential f.h n R q 0).toReal) ∂(P.prod (Measure.infinitePi U.law)) :=
        integral_congr_ae (Eventually.of_forall hEq)
      _ = (∫ q, periodExcess f.h n q.1 (R.rule q) 0 ∂(P.prod (Measure.infinitePi U.law))) -
          (∫ q, (cutPotential f.h n R q 1).toReal ∂(P.prod (Measure.infinitePi U.law))) +
          ∫ q, (cutPotential f.h n R q 0).toReal ∂(P.prod (Measure.infinitePi U.law)) := by
        rw [integral_add (hQ.sub' hB) hA, integral_sub hQ hB]
      _ = _ := by rw [integral_cutPotential_one f.h hPF hint R]; ring
  rw [← h1]
  exact integral_nonneg_of_ae hD

end AhlbergHoffman.Strict.Improvement.PeriodMeanNonnegAux
