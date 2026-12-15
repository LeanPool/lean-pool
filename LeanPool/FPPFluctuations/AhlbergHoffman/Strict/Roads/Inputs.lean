/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Measurable
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.AdmissibleRoad
import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Cylinder

/-! # Shifting the complete road input and the first cuts

The private product law, its spatial
shift, and the original environment are retained explicitly.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Roads

/-- Borel measurable structure on the Euclidean plane. -/
local instance : MeasurableSpace Plane := borel Plane

/-- Translate an auxiliary sample configuration by permuting its indices. -/
def privateShift (U : PrivateField) (z : ℤ × ℤ) (u : U.Index → U.Sample) : U.Index → U.Sample :=
  u ∘ U.shift z

/-- Translate the edge environment and the private samples together. -/
def inputShift (U : PrivateField) (z : ℤ × ℤ)
    (q : Config × (U.Index → U.Sample)) : Config × (U.Index → U.Sample) :=
  (Shape.shift z q.1, privateShift U z q.2)

theorem measurePreserving_privateShift (U : PrivateField) (z : ℤ × ℤ) :
    letI := U.sampleMeasurable
    MeasurePreserving (privateShift U z) (Measure.infinitePi U.law) (Measure.infinitePi U.law) := by
  let := U.sampleMeasurable
  have := U.countable_index
  have (i : U.Index) := U.probability i
  refine ⟨measurable_pi_iff.2 (fun _ => measurable_pi_apply _), ?_⟩
  have hL : (fun i => U.law ((U.shift z).symm i)) = U.law := by
    funext i
    have hh := U.law_shift z ((U.shift z).symm i)
    simpa only [Equiv.apply_symm_apply] using hh.symm
  have hh := Measure.infinitePi_map_piCongrLeft U.law (U.shift z).symm
  rw [hL] at hh
  convert hh using 2
  funext u i
  simpa only [Equiv.symm_apply_apply, privateShift, Function.comp_apply] using
    (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : U.Index => U.Sample)
      (U.shift z).symm u ((U.shift z) i)).symm

theorem measurePreserving_inputShift {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (U : PrivateField) (z : ℤ × ℤ) :
    letI := U.sampleMeasurable
    MeasurePreserving (inputShift U z) (P.prod (Measure.infinitePi U.law))
      (P.prod (Measure.infinitePi U.law)) := by
  let := U.sampleMeasurable
  have := U.countable_index
  have (i : U.Index) := U.probability i
  exact (Shape.measurePreserving_shift hPF z).prod (measurePreserving_privateShift U z)

/-- Position on the road at the cut of the indicated integer clock level. -/
def roadCut {P : Measure Config} [IsProbabilityMeasure P] {n : ℕ+}
    {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {r : ℝ} {U : PrivateField}
    (R : AdmissibleRoad P n frame d r U) (q : Config × (U.Index → U.Sample)) (t : ℝ) : Plane :=
  walkPoint (R.rule q) (cutParameter (R.rule q) t)

theorem measurable_roadCut {P : Measure Config} [IsProbabilityMeasure P] {n : ℕ+}
    {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {r : ℝ} {U : PrivateField}
    (R : AdmissibleRoad P n frame d r U) (t : ℝ) :
    letI := U.sampleMeasurable
    Measurable (fun q => roadCut R q t) := by
  let := U.sampleMeasurable
  exact measurable_cutPoint R.measurable_rule t

theorem ae_roadCut_tracking {P : Measure Config} [IsProbabilityMeasure P] {n : ℕ+}
    {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {r : ℝ} {U : PrivateField}
    (R : AdmissibleRoad P n frame d r U) :
    letI := U.sampleMeasurable
    ∀ᵐ q ∂(P.prod (Measure.infinitePi U.law)), ∀ t : ℝ,
      ‖frame ((1 / (n : ℝ)) • roadCut R q t - t • d)‖ ≤ r := by
  let := U.sampleMeasurable
  filter_upwards [R.tracking] with q hq
  intro t
  simpa only [roadCut, clock_cutParameter] using hq (cutParameter (R.rule q) t)

end AhlbergHoffman.Strict.Roads
