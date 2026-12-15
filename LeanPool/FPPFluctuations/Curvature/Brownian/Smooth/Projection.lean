/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Defs
public import Mathlib.MeasureTheory.Measure.Prod
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Cov.Decomp
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Law
import Mathlib.Probability.Independence.Basic

/-! Reconstruction with one standard Gaussian coordinate and the orthogonal residual. -/

@[expose] public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

/-- The component of an increment vector in the direction `w`. -/
def smoothGaussianDot {ι : Type*} [Fintype ι] (w ξ : ι → ℝ) : ℝ := ∑ j, w j * ξ j

/-- Orthogonal residual after removing the component along the unit vector `w`. -/
def smoothGaussianResidual {ι : Type*} [Fintype ι] (w ξ : ι → ℝ) : ι → ℝ :=
  ξ - smoothGaussianDot w ξ • w

/-- A fresh standard normal coordinate restores the component along `w`. -/
noncomputable def smoothGaussianRestore {ι : Type*} [Fintype ι] (v : ℝ≥0)
    (w ξ : ι → ℝ) (g : ℝ) : ι → ℝ :=
  smoothGaussianResidual w ξ + (g * Real.sqrt v) • w

@[fun_prop]
theorem smooth_measurable_gaussianDot {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    Measurable (smoothGaussianDot w) := by
  unfold smoothGaussianDot
  fun_prop

theorem smooth_hasLaw_gaussianDot {ι : Type*} [Fintype ι] (v : ℝ≥0)
    (w : ι → ℝ) (hw : ∑ j, w j ^ 2 = 1) :
    HasLaw (smoothGaussianDot w) (gaussianReal 0 v) (gaussIncrLaw ι v) := by
  unfold smoothGaussianDot
  simpa only [hw, Real.toNNReal_one, one_mul] using
    hasLaw_sum_mul_gaussIncrLaw ι v w

theorem smooth_gaussianDot_restore {ι : Type*} [Fintype ι] (v : ℝ≥0)
    (w : ι → ℝ) (hw : ∑ j, w j ^ 2 = 1) (ξ : ι → ℝ) (g : ℝ) :
    smoothGaussianDot w (smoothGaussianRestore v w ξ g) = g * Real.sqrt v := by
  unfold smoothGaussianRestore smoothGaussianResidual
  have hoff (a b : ℝ) : ∑ j, w j * (ξ j - a * w j + b * w j) =
      smoothGaussianDot w ξ - a * (∑ j, w j ^ 2) + b * (∑ j, w j ^ 2) := by
    unfold smoothGaussianDot
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  change (∑ j, w j * (ξ j - smoothGaussianDot w ξ * w j + (g * Real.sqrt v) * w j)) = _
  rw [hoff, hw, mul_one, sub_self, zero_add, mul_one]

theorem smooth_measurePreserving_gaussianRestore {ι : Type*} [Fintype ι] (v : ℝ≥0)
    (w : ι → ℝ) (hw : ∑ j, w j ^ 2 = 1) :
    MeasurePreserving (fun p : (ι → ℝ) × ℝ => smoothGaussianRestore v w p.1 p.2)
      ((gaussIncrLaw ι v).prod (gaussianReal 0 1)) (gaussIncrLaw ι v) := by
  let c (g : ℝ) : Fin 1 → ℝ := fun _ => g * Real.sqrt v
  have hc : MeasurePreserving c (gaussianReal 0 1) (gaussIncrLaw (Fin 1) v) := by
    have hg : MeasurePreserving (fun g : ℝ => g * Real.sqrt v) (gaussianReal 0 1) (gaussianReal 0
      v) := by
      refine ⟨by fun_prop, ?_⟩
      simp_rw [mul_comm _ (Real.sqrt (v : ℝ))]
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      exact NNReal.coe_injective (Real.sq_sqrt v.coe_nonneg)
    have hconst : MeasurePreserving (fun g : ℝ => fun _ : Fin 1 => g)
        (gaussianReal 0 v) (gaussIncrLaw (Fin 1) v) := by
      let F : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
      have hF : MeasurePreserving F (gaussIncrLaw (Fin 1) v) (gaussianReal 0 v) :=
        measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 v) default
      exact hF.symm
    exact hconst.comp hg
  have horth (k l : Fin 1) : ∑ j, w j * w j = if k = l then 1 else 0 := by
    rw [ite_eq_left (Subsingleton.elim k l)]
    simpa only [pow_two] using hw
  have hd := measurePreserving_gaussIncrLaw_decomp ι 1 v (fun _ => w) horth
  have h := hd.comp ((hc.prod (MeasurePreserving.id (gaussIncrLaw ι v))).comp
    (Measure.measurePreserving_swap (μ := gaussIncrLaw ι v) (ν := gaussianReal 0 1)))
  convert h using 1
  funext p j
  simp only [Function.comp_apply, Prod.map, Prod.swap, id_eq, Fin.sum_univ_one, c,
    smoothGaussianRestore, smoothGaussianResidual, smoothGaussianDot,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem smooth_measurePreserving_gaussianRestore_prod {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] (v : ℝ≥0)
    (w : ι → ℝ) (hw : ∑ j, w j ^ 2 = 1) :
    MeasurePreserving (fun p : (α × (ι → ℝ)) × ℝ =>
      (p.1.1, smoothGaussianRestore v w p.1.2 p.2))
      ((P.prod (gaussIncrLaw ι v)).prod (gaussianReal 0 1)) (P.prod (gaussIncrLaw ι v)) :=
  ((MeasurePreserving.id P).prod (smooth_measurePreserving_gaussianRestore v w hw)).comp
    (measurePreserving_prodAssoc P (gaussIncrLaw ι v) (gaussianReal 0 1))

end FPPCurvature
