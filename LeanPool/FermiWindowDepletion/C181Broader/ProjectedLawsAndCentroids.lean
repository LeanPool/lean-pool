/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.PhysicalRoofQuantileInverse
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith

/-! # Projected Laws And Centroids -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Pointwise
namespace C181Broader

private theorem mass_in_unit {d : ℕ} (K : Set ((Fin d → ℝ) × ℝ)) (kc : IsCompact K) (one :
  volume.real K = 1)
    (u : ((Fin d → ℝ) × ℝ) →L[ℝ] ℝ) (t : ℝ) : roofCutMass K u t ∈ Icc (0 : ℝ) 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  rw [← one, roofCutMass, measureReal_restrict_apply (u.continuous.measurable measurableSet_Iic)]
  exact ENNReal.toReal_mono kc.measure_ne_top (measure_mono inter_subset_right)

private theorem eq_unit_of_same_lower {a b : ℝ} (a0 : a ∈ Icc (0 : ℝ) 1) (b0 : b ∈ Icc (0 : ℝ) 1)
    (iff : ∀ p ∈ Ioo (0 : ℝ) 1, p ≤ a ↔ p ≤ b) : a=b := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · have h : (a + b) / 2 ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith only [a0.1, b0.2, lt]
    have k := (iff _ h).2 (by linarith only [lt])
    linarith only [lt, k]
  · have h : (a + b) / 2 ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith only [b0.1, a0.2, gt]
    have k := (iff _ h).1 (by linarith only [gt])
    linarith only [gt, k]

/-- The integral of the position vector over the unit-volume roof. -/
@[expose] def unitRoofCentroid {d : ℕ} (K : Set ((Fin d → ℝ) × ℝ)) : ((Fin d→ℝ)×ℝ) :=
  ∫ x in K, x

/-- Normalized projected laws, not just equal medians. The amount by which
their scalar projections translate is FORCED to be the projection of a
single vector (the difference of the original Bochner centroids). -/
theorem projected_quantile_shift_is_centroid {d : ℕ} (X Y : Set ((Fin d → ℝ) × ℝ))
    (xc : IsCompact X) (yc : IsCompact Y) (xn : X.Nonempty) (yn : Y.Nonempty)
    (xv : Convex ℝ X) (yv : Convex ℝ Y) (ox : volume.real X = 1) (oy : volume.real Y = 1)
    (u : ((Fin d → ℝ) × ℝ) →L[ℝ] ℝ) (onto : Function.Surjective u) (c : ℝ)
    (q : ∀ p ∈ Ioo (0 : ℝ) 1, roofQuantile X u p = roofQuantile Y u p + c) :
    (volume.restrict X).map u = (volume.restrict Y).map (fun x => u x + c) ∧
    c = u (unitRoofCentroid X-unitRoofCentroid Y) := by
  let μ := (volume : Measure ((Fin d→ℝ)×ℝ)).restrict X
  let ν := (volume : Measure ((Fin d→ℝ)×ℝ)).restrict Y
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr xc.measure_ne_top
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr yc.measure_ne_top
  have CDF (t : ℝ) : roofCutMass X u t = roofCutMass Y u (t-c) := by
    apply eq_unit_of_same_lower (mass_in_unit X xc ox u t) (mass_in_unit Y yc oy u _)
    intro p hp
    have xx := (roofQuantile_order X xc xn xv u onto (by rw [ox];exact hp) t).1
    have yy := (roofQuantile_order Y yc yn yv u onto (by rw [oy];exact hp) (t-c)).1
    rw [← xx, ← yy, q p hp]
    exact le_sub_iff_add_le.symm
  have mbl : Measurable (fun x => u x + c) := u.continuous.measurable.add_const c
  have law : μ.map u = ν.map (fun x => u x + c) := by
    apply Measure.ext_of_Iic
    intro t
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    rw [Measure.map_apply u.continuous.measurable measurableSet_Iic, Measure.map_apply mbl
      measurableSet_Iic]
    have pre : (fun x => u x + c) ⁻¹' Iic t = u ⁻¹' Iic (t-c) := by
      ext x
      change u x + c ≤ t ↔ u x ≤ t-c
      exact le_sub_iff_add_le.symm
    rw [pre]
    exact CDF t
  refine ⟨law, ?_⟩
  have wm := congrArg (fun ρ : Measure ℝ => ∫ x : ℝ, id x ∂ρ) law
  rw [integral_map (μ:=μ) (f:=id) u.continuous.measurable.aemeasurable
    measurable_id.aestronglyMeasurable,
    integral_map (μ:=ν) (f:=id) mbl.aemeasurable measurable_id.aestronglyMeasurable] at wm
  have intX : Integrable (fun x : (Fin d→ℝ)×ℝ => x) μ := continuousOn_id.integrableOn_compact xc
  have intY : Integrable (fun x : (Fin d→ℝ)×ℝ => x) ν := continuousOn_id.integrableOn_compact yc
  change (∫ x, u x ∂μ) = ∫ x, (u x + c) ∂ν at wm
  rw [integral_add (u.integrable_comp intY) (integrable_const _), integral_const] at wm
  have vol : ν.real univ=1 := (measureReal_restrict_apply_univ (μ := volume) Y).trans oy
  rw [vol, one_smul, show (∫ x, u x ∂μ)=u (unitRoofCentroid X) from u.integral_comp_comm intX,
    show (∫ x, u x ∂ν)=u (unitRoofCentroid Y) from u.integral_comp_comm intY] at wm
  rw [map_sub];linarith only [wm]

end C181Broader
