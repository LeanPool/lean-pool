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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World

/-!
# Helpers for the concatenated road

Source: Part V, Definition 3.2 and Section 3.3. Three small facts used to assemble the admissible
road from the
concatenated rule: a set measurable for the coordinates of `E₀` is measurable for the product
sigma-algebra, the
period vector `m z` of the nominal line, and the mean of the period excess (the integral over the
product with the
private field only involves the first coordinate, and every shifted patch cost has the same mean by
shift
invariance).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ConcatRoadAux

open AhlbergHoffman.Strict

/-- A set measurable for the coordinates in `E₀` is measurable for the product sigma-algebra. -/
theorem measurableSet_of_comap (E₀ : Set Edge) (s : Set Config)
    (hs : MeasurableSet[MeasurableSpace.comap
      (fun ω : Config => fun e : E₀ => ω e.val) inferInstance] s) :
    MeasurableSet s := by
  have hm : Measurable (fun ω : Config => fun e : E₀ => ω e.val) :=
    Measurable.of_eval fun e => measurable_pi_apply e.val
  exact hm.comap_le _ hs

/-- The plane vector of `m • z` is `m` times that of `z`. -/
theorem toPlane_nsmul (m : ℕ) (z : ℤ × ℤ) : toPlane (m • z) = (m : ℝ) • toPlane z := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- Every shifted patch cost has the same mean as the patch cost, by shift invariance of the
weights.
-/
theorem integral_shift_cost (P : Measure Config)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (z : ℤ × ℤ) (γ : Config → grid.Walk 0 z) (j : ℤ) :
    ∫ ω, ((walkCost (ω ∘ Bridge.edgeShift (j • z)) (γ (ω ∘ Bridge.edgeShift (j • z))) : ℝ≥0) : ℝ)
      ∂P =
      ∫ ω, ((walkCost ω (γ ω) : ℝ≥0) : ℝ) ∂P := by
  have hmp := Bridge.measurePreserving_edgeShift (j • z) hPF
  have h := hmp.integral_comp' (g := fun ω : Config => ((walkCost ω (γ ω) : ℝ≥0) : ℝ))
  simpa only [coe_compEquiv] using h

/-- An integral over the product with the private field of a function of the first coordinate. -/
theorem integral_prod_fst (P : Measure Config) (U : PrivateField)
    (f : Config → ℝ) (hf : AEStronglyMeasurable f P) :
    letI := U.sampleMeasurable
    ∫ q : Config × (U.Index → U.Sample), f q.1 ∂(P.prod (Measure.infinitePi U.law)) =
      ∫ ω, f ω ∂P := by
  let := U.sampleMeasurable
  have : ∀ j, IsProbabilityMeasure (U.law j) := U.probability
  have hfst : MeasurePreserving (Prod.fst : Config × (U.Index → U.Sample) → Config)
      (P.prod (Measure.infinitePi U.law)) P := measurePreserving_fst
  have hf' : AEStronglyMeasurable f
      (Measure.map Prod.fst (P.prod (Measure.infinitePi U.law))) := by
    rw [hfst.map_eq]
    exact hf
  have h := integral_map hfst.measurable.aemeasurable hf'
  rw [hfst.map_eq] at h
  exact h.symm

/-- Every shifted patch cost is integrable. -/
theorem integrable_shift_cost (P : Measure Config)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (z : ℤ × ℤ) (γ : Config → grid.Walk 0 z)
    (hint : Integrable (fun ω : Config => ((walkCost ω (γ ω) : ℝ≥0) : ℝ)) P) (j : ℤ) :
    Integrable (fun ω : Config =>
      ((walkCost (ω ∘ Bridge.edgeShift (j • z)) (γ (ω ∘ Bridge.edgeShift (j • z))) : ℝ≥0) : ℝ))
      P := by
  have hmp : MeasurePreserving (fun ω : Config => ω ∘ ⇑(Bridge.edgeShift (j • z))) P P := by
    simpa only [coe_compEquiv] using Bridge.measurePreserving_edgeShift (j • z) hPF
  exact hmp.integrable_comp_of_integrable hint

/-- The sum of the `m` shifted patch costs minus a constant is integrable. -/
theorem integrable_period_sum (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (m : ℕ) (z : ℤ × ℤ) (γ : Config → grid.Walk 0 z)
    (hint : Integrable (fun ω : Config => ((walkCost ω (γ ω) : ℝ≥0) : ℝ)) P) (c : ℝ) :
    Integrable (fun ω : Config => ((∑ j ∈ Finset.Ico ((0 : ℤ) * m) (((0 : ℤ) + 1) * m),
        ((walkCost (ω ∘ Bridge.edgeShift (j • z)) (γ (ω ∘ Bridge.edgeShift (j • z))) : ℝ≥0) : ℝ)) -
          c)) P :=
  (integrable_finsetSum _ fun j _ => integrable_shift_cost P F hPF z γ hint j).sub
    (integrable_const c)

/-- The mean of the sum of the `m` shifted patch costs minus a constant. -/
theorem integral_period_sum (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (m : ℕ) (z : ℤ × ℤ) (γ : Config → grid.Walk 0 z)
    (hint : Integrable (fun ω : Config => ((walkCost ω (γ ω) : ℝ≥0) : ℝ)) P) (c : ℝ) :
    ∫ ω, ((∑ j ∈ Finset.Ico ((0 : ℤ) * m) (((0 : ℤ) + 1) * m),
        ((walkCost (ω ∘ Bridge.edgeShift (j • z)) (γ (ω ∘ Bridge.edgeShift (j • z))) : ℝ≥0) : ℝ)) -
          c) ∂P =
      m * (∫ ω, ((walkCost ω (γ ω) : ℝ≥0) : ℝ) ∂P) - c := by
  rw [integral_sub (integrable_finsetSum _ fun j _ => integrable_shift_cost P F hPF z γ hint j)
    (integrable_const c),
    integral_finsetSum _ fun j _ => integrable_shift_cost P F hPF z γ hint j,
    Finset.sum_congr rfl fun j _ => integral_shift_cost P F hPF z γ j]
  simp

end AhlbergHoffman.Strict.Improvement.ConcatRoadAux
