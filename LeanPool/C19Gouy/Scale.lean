/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Gouy.Readout
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Changing variables in the Gaussian detector ratio -/

@[expose] public section

namespace Gouy

open C19Airy Ehrenfest MeasureTheory Stage1Native.SharedAction Set
open scoped Ehrenfest

noncomputable section

/-- The half-open principal momentum cell in turns. -/
def turnCell : Set (Fin 3 → ℝ) := univ.pi fun _ => Ioc (-(1 / 2 : ℝ)) (1 / 2)

theorem measurable_turnCell : MeasurableSet turnCell :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem chartMeasure_restrict : chartMeasure = volume.restrict turnCell := by
  rw [turnCell, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  rfl

/-- Multiplication by positive coordinate scales, with the inverse written componentwise. -/
def diagonalScale (scale : Fin 3 → ℝ) (h : ∀ i, scale i ≠ 0) :
    (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x i := scale i * x i
  invFun x i := x i / scale i
  left_inv x := by funext i; field_simp [h i]
  right_inv x := by funext i; field_simp [h i]
  map_add' x y := by funext i; exact mul_add _ _ _
  map_smul' r x := by funext i; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Undo the individual angular widths, returning the ordinary Fourier chart. -/
def liftScaled (scale v : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => v i / scale i

/-- The expanded principal cell in unit Gaussian coordinates. -/
def scaledCell (scale : Fin 3 → ℝ) : Set (Fin 3 → ℝ) := liftScaled scale ⁻¹' turnCell

theorem continuous_liftScaled (scale : Fin 3 → ℝ) : Continuous (liftScaled scale) := by
  unfold liftScaled
  fun_prop

theorem measurable_scaledCell (scale : Fin 3 → ℝ) : MeasurableSet (scaledCell scale) :=
  measurable_turnCell.preimage (continuous_liftScaled scale).measurable

private theorem diagonal_continuous (scale : Fin 3 → ℝ) (h : ∀ i, scale i ≠ 0) :
    Continuous (diagonalScale scale h) := by
  change Continuous (fun (x : Fin 3 → ℝ) i => scale i * x i)
  fun_prop

private theorem diag_preimage_cell (scale : Fin 3 → ℝ) (h : ∀ i, scale i ≠ 0) :
    (diagonalScale scale h) ⁻¹' scaledCell scale = turnCell := by
  ext x
  have hx : liftScaled scale (diagonalScale scale h x) = x :=
    (diagonalScale scale h).symm_apply_apply x
  change liftScaled scale (diagonalScale scale h x) ∈ turnCell ↔ x ∈ turnCell
  rw [hx]

private theorem diag_volume_map (scale : Fin 3 → ℝ) (h : ∀ i, scale i ≠ 0) :
    Measure.map (diagonalScale scale h) chartMeasure =
      ENNReal.ofReal |(LinearMap.det (diagonalScale scale h).toLinearMap)⁻¹| •
        volume.restrict (scaledCell scale) := by
  let L := diagonalScale scale h
  have hm := (diagonal_continuous scale h).measurable
  have hdet : LinearMap.det L.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hvol : Measure.map L volume =
      ENNReal.ofReal |(LinearMap.det L.toLinearMap)⁻¹| • volume :=
    Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet
  rw [chartMeasure_restrict]
  have hrestr : (volume.restrict turnCell).map L = (volume.map L).restrict (scaledCell scale) := by
    ext s hs
    rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs),
      Measure.restrict_apply hs, Measure.map_apply hm (hs.inter (measurable_scaledCell scale)),
      Set.preimage_inter, diag_preimage_cell scale h]
  rw [hrestr, hvol, Measure.restrict_smul]

/-- Rescaled Gaussian chart integrals share one nonzero Jacobian factor,
independent of the time layer. -/
theorem chart_change (scale : Fin 3 → ℝ) (h : ∀ i, scale i ≠ 0)
    (f : (Fin 3 → ℝ) → ℂ) (hf : Continuous f) :
    (∫ u, f u ∂chartMeasure) =
       (|(LinearMap.det (diagonalScale scale h).toLinearMap)⁻¹| : ℝ) •
        ∫ v in scaledCell scale, f (liftScaled scale v) := by
  let L := diagonalScale scale h
  let g := f ∘ liftScaled scale
  have hm := (diagonal_continuous scale h).measurable
  have hg : Continuous g := hf.comp (continuous_liftScaled scale)
  have he : (∫ v, g v ∂Measure.map L chartMeasure) = ∫ u, f u ∂chartMeasure := by
    rw [integral_map hm.aemeasurable hg.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with u
    change f (L.symm (L u)) = f u
    rw [L.symm_apply_apply]
  rw [← he, diag_volume_map scale h, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

end

end Gouy
