/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Defs
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Shift.Pi
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Data.Int.Interval

/-! Gaussian shifts with an independent factor, and the constant drift on a grid. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

theorem integral_prod_gaussIncrLaw_add {α : Type*} [MeasurableSpace α] (P : Measure α)
    (ι : Type*) [Fintype ι] (v : ℝ≥0) (hv : v ≠ 0) (δ : ι → ℝ)
    (f : α × (ι → ℝ) → ℝ) :
    ∫ z, f (z.1, z.2 + δ) ∂(P.prod (gaussIncrLaw ι v)) =
      ∫ z, f z * Real.exp (∑ j, δ j * z.2 j / v - ∑ j, δ j ^ 2 / (2 * v))
        ∂(P.prod (gaussIncrLaw ι v)) := by
  let G := gaussIncrLaw ι v
  let : IsProbabilityMeasure G := by dsimp [G, gaussIncrLaw]; infer_instance
  let e : (α × (ι → ℝ)) ≃ᵐ (α × (ι → ℝ)) :=
    (MeasurableEquiv.refl α).prodCongr (MeasurableEquiv.addRight δ)
  let g : (ι → ℝ) → ℝ≥0∞ := fun ξ =>
    ENNReal.ofReal (Real.exp (∑ j, δ j * ξ j / v - ∑ j, δ j ^ 2 / (2 * v)))
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hmap : (P.prod G).map e = P.prod (G.map (fun ξ => ξ + δ)) := by
    change (P.prod G).map (Prod.map id (fun ξ => ξ + δ)) = _
    rw [← Measure.map_prod_map P G measurable_id (by fun_prop), Measure.map_id]
  change (∫ z, f (e z) ∂(P.prod G)) = _
  rw [← integral_map_equiv e f, hmap, gaussIncrLaw_map_add ι v hv δ, prod_withDensity_right hg]
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := fun z : α × (ι → ℝ) => g z.2) (hg.comp measurable_snd)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
  simp only [g, ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, mul_comm]

theorem integral_prod_gaussIncrLaw_add_const {α : Type*} [MeasurableSpace α] (P : Measure α)
 (K : ℕ) (v : ℝ≥0) (hv : v ≠ 0) (c : ℝ)
    (f : α × (GridEdge K → ℝ) → ℝ) :
    ∫ z, f (z.1, z.2 + fun _ => c) ∂(P.prod (gaussIncrLaw (GridEdge K) v)) =
      ∫ z, f z * Real.exp (c * (∑ j, z.2 j) / v - K * c ^ 2 / v)
        ∂(P.prod (gaussIncrLaw (GridEdge K) v)) := by
  rw [integral_prod_gaussIncrLaw_add P (GridEdge K) v hv]
  have hcard : Fintype.card (GridEdge K) = 2 * K := by
    rw [Fintype.card_coe, Int.card_Ico]
    omega
  congr 1
  funext z
  congr 2
  rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  push_cast
  ring

end FPPCurvature
