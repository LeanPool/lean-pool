/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Inputs
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Interpolation
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Calibration.Defect
import Mathlib.MeasureTheory.Function.Floor

/-! # Calibration along the road occurrences

The finite-sum cost in the
definition of the road cost dominates the interpolated calibration increment.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Roads

/-- Vertex potential interpolated along the parametrized walk. -/
def occurrencePotential (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (ω : Config) (p : ParametrizedWalk) (u : ℝ) : ℝ :=
  interpolateSequence (fun k => B ω 0 (p.val.1 k)) u

/-- Lattice edge and traversal fraction defining the road position at parameter `u`. -/
def occurrenceRepresentation (p : ParametrizedWalk) (u : ℝ) :
    MetricGraph.Representation (walkPointGraph p u) where
  startVertex := p.val.1 ⌊u⌋
  endVertex := p.val.1 (⌊u⌋ + 1)
  adjacent := p.property.1 _
  fraction := ⟨u - (⌊u⌋ : ℤ), occurrenceFraction_nonneg u, occurrenceFraction_le_one u⟩
  point_eq := by simp only [walkPointGraph, walkPoint, AffineMap.lineMap_apply_module]

theorem graphPotential_walkPointGraph (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (ω : Config) (p : ParametrizedWalk) (u : ℝ) :
    Calibration.graphPotential B ω (walkPointGraph p u) = occurrencePotential B ω p u := by
  rw [Calibration.graphPotential, MetricGraph.interpolate_eq _ (occurrenceRepresentation p u)]
  rfl

theorem measurable_occurrencePotential {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Config} {h : Plane →L[ℝ] ℝ}
    {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} (hB : Calibration.IsCalibration P h B)
    {e : Ω → Config} (he : Measurable e) {R : Ω → ParametrizedWalk}
    (hR : Measurable (fun q => (R q).val)) {u : Ω → ℝ} (hu : Measurable u) :
    Measurable (fun q => occurrencePotential B (e q) (R q) (u q)) := by
  have hf : Measurable (fun q => ⌊u q⌋) := Int.measurable_floor.comp hu
  have hc : Measurable (fun q => u q - (⌊u q⌋ : ℤ)) :=
    hu.fun_sub ((measurable_of_countable (fun i : ℤ => (i : ℝ))).comp hf)
  have hb : Measurable (fun q : Config × (ℤ × ℤ) => B q.1 0 q.2) :=
    measurable_from_prod_countable_left fun z => hB.measurable 0 z
  have h0 := hb.comp (he.prodMk (measurable_walkVertex hR hf))
  have h1 := hb.comp (he.prodMk (measurable_walkVertex hR (hf.add_const 1)))
  exact ((measurable_const.fun_sub hc).fun_mul h0).fun_add (hc.fun_mul h1)

theorem occurrencePotential_reindex {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} {ω : Config}
    (ha : ∀ x y z, B ω x z = B ω x y + B ω y z)
    (hc : ∀ z x y, B (Shape.shift z ω) x y = B ω (x + z) (y + z))
    {p q : ParametrizedWalk} (k : ℤ) (z : ℤ × ℤ)
    (hv : ∀ j : ℤ, p.val.1 (j + k) = q.val.1 j + z) (u : ℝ) :
    occurrencePotential B ω p (u + k) =
      occurrencePotential B (Shape.shift z ω) q u + B ω 0 z := by
  apply interpolateSequence_reindex
  intro j
  rw [hv]
  have hh := ha 0 z (q.val.1 j + z)
  have hs := hc z 0 (q.val.1 j)
  rw [zero_add] at hs
  linarith only [hh, hs]

theorem ae_period_calibration_le_cost {P : Measure Config} [IsProbabilityMeasure P]
    {h : Plane →L[ℝ] ℝ} {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    (hB : Calibration.IsCalibration P h B) {n : ℕ+}
    {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {r : ℝ} {U : PrivateField}
    (R : AdmissibleRoad P n frame d r U) :
    letI := U.sampleMeasurable
    ∀ᵐ q ∂(P.prod (Measure.infinitePi U.law)), ∀ i : ℤ,
      occurrencePotential B q.1 (R.rule q) (cutParameter (R.rule q) (i + 1)) -
        occurrencePotential B q.1 (R.rule q) (cutParameter (R.rule q) i) ≤
          roadPeriodCost q.1 (R.rule q) i := by
  let := U.sampleMeasurable
  have := U.countable_index
  have (i : U.Index) := U.probability i
  have hmp : MeasurePreserving Prod.fst (P.prod (Measure.infinitePi U.law)) P :=
    measurePreserving_fst
  have hh := hmp.quasiMeasurePreserving.ae hB.ae_edge_domination
  filter_upwards [hh] with q hq
  intro i
  apply interpolateSequence_sub_le_sum _ _ ?_
    (monotone_cutParameter (R.rule q) (by norm_num))
  intro k
  exact (le_abs_self _).trans (hq _ _ ((R.rule q).property.1 k))

end AhlbergHoffman.Strict.Roads
