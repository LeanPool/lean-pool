/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Defs
public import Mathlib.MeasureTheory.Measure.WithDensity
import LeanPool.FPPFluctuations.Lattice.PowMinLaw.Product

/-! Densities of translated Gaussian increment laws. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

private theorem gaussianReal_shift_density (v : ℝ≥0) (hv : v ≠ 0) (d : ℝ) :
    gaussianReal d v = (gaussianReal 0 v).withDensity
      (fun x => ENNReal.ofReal (Real.exp (d * x / v - d ^ 2 / (2 * v)))) := by
  let g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (d * x / v - d ^ 2 / (2 * v)))
  have hg : Measurable g := by dsimp [g]; fun_prop
  rw [gaussianReal_of_var_ne_zero d hv, gaussianReal_of_var_ne_zero 0 hv]
  change volume.withDensity (gaussianPDF d v) = (volume.withDensity (gaussianPDF 0 v)).withDensity g
  rw [← withDensity_mul volume (measurable_gaussianPDF _ _) hg]
  congr 1
  funext x
  change ENNReal.ofReal (gaussianPDFReal d v x) =
    ENNReal.ofReal (gaussianPDFReal 0 v x) * g x
  dsimp only [g]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hexp : -(x - d) ^ 2 / (2 * (v : ℝ)) =
      -x ^ 2 / (2 * (v : ℝ)) + (d * x / v - d ^ 2 / (2 * v)) := by
    field_simp
    ring
  simp only [gaussianPDFReal_def, sub_zero, hexp, Real.exp_add, mul_assoc]

/-- Translating every Gaussian increment gives an explicit density on the original product law. -/
theorem gaussIncrLaw_map_add (ι : Type*) [Fintype ι] (v : ℝ≥0) (hv : v ≠ 0) (δ : ι → ℝ) :
    (gaussIncrLaw ι v).map (fun ξ => ξ + δ) =
      (gaussIncrLaw ι v).withDensity (fun ξ =>
        ENNReal.ofReal (Real.exp (∑ j, δ j * ξ j / v - ∑ j, δ j ^ 2 / (2 * v)))) := by
  let g : ι → ℝ → ℝ≥0∞ := fun j x =>
    ENNReal.ofReal (Real.exp (δ j * x / v - δ j ^ 2 / (2 * v)))
  have hg (j : ι) : Measurable (g j) := by dsimp [g]; fun_prop
  have hmap (j : ι) : (gaussianReal 0 v).map (fun x => x + δ j) = gaussianReal (δ j) v := by
    simpa only [zero_add] using gaussianReal_map_add_const (μ := 0) (v := v) (δ j)
  let (j : ι) : SigmaFinite ((gaussianReal 0 v).map (fun x => x + δ j)) := by
    rw [hmap]
    infer_instance
  let (j : ι) : IsProbabilityMeasure ((gaussianReal 0 v).withDensity (g j)) := by
    rw [← gaussianReal_shift_density v hv (δ j)]
    infer_instance
  have hpi := Measure.pi_map_pi (μ := fun _ : ι => gaussianReal 0 v)
    (f := fun j x => x + δ j) (fun j => (measurable_id.add_const (δ j)).aemeasurable)
  unfold gaussIncrLaw
  rw [show (fun ξ : ι → ℝ => ξ + δ) = (fun ξ j => ξ j + δ j) by rfl, hpi]
  have htilt : (fun j : ι => (gaussianReal 0 v).map (fun x => x + δ j)) =
      (fun j => (gaussianReal 0 v).withDensity (g j)) :=
    funext fun j => (hmap j).trans (gaussianReal_shift_density v hv (δ j))
  rw [htilt]
  change Measure.pi (fun j => (gaussianReal 0 v).withDensity (g j)) = _
  rw [FPPLattice.pow_pi_withDensity hg]
  congr 1
  funext ξ
  rw [← Finset.sum_sub_distrib, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg
    (fun _ _ => Real.exp_nonneg _)]

end FPPCurvature
