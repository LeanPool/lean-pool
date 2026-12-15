/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualWideWindowExterior
import all LeanPool.FermiWindowDepletion.C181Broader.ReverseCellAverage
import Mathlib.Tactic.Linarith

/-! # Eq14 Actual Wide Window Inner -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Pointwise

namespace C181Broader

private theorem eq14_fundamental_subset_concentric_inner {d : ℕ} (h q : ℝ) (k : Fin d → ℤ) :
    eq14PhysicalPeriodFundamental (q * h) (eq14PhysicalPeriodTranslate h k) ⊆
      eq14ConcentricPhysicalSubcube h k q := by
  intro x hx i hi
  unfold eq14PhysicalPeriodFundamental at hx
  have hx' := (eq14_mem_translated_aperture _ _ _).1 hx
  have h' := hx' i hi
  change (↑((0 : Fin d → ℤ) i) : ℝ) * (q * h)-(q * h) / 2 ≤ x.ofLp i - h * (k i : ℝ) ∧
    x.ofLp i - h * (k i : ℝ) < (↑((0 : Fin d → ℤ) i) : ℝ) * (q * h) + (q * h) / 2 at h'
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, zero_sub, zero_add] at h'
  change (k i : ℝ) * h-q * h / 2 ≤ x.ofLp i ∧ x.ofLp i ≤ (k i : ℝ) * h + q * h / 2
  constructor <;> linarith only [h'.1, h'.2, mul_comm h (k i : ℝ)]

/-- Genuine Gram lower bound on the whole native fundamental space after
positive localization. The power-two of the plateau is explicit. -/
theorem eq14_wide_window_physical_inner {d : ℕ} (h : ℝ) (k : Fin d → ℤ)
    {q q' : ℝ} (hh : 0 < h) (hq₀ : 0 < q) (hq : q < q')
    (K : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ)
    (η : PhysicalSpace d → ℝ≥0∞) (hMass : (∫⁻ y, η y) = 1) :
    (∫⁻ y in Metric.closedBall (0 : PhysicalSpace d) ((q'-q) * h / 4), η y)^2 *
      ENNReal.ofReal (∑ j ∈ K, ‖a j‖^2) ≤
      ∫⁻ x in eq14ConcentricPhysicalSubcube h k q,
        eq14WideWindowPhysicalEnergy (q * h) (eq14PhysicalPeriodTranslate h k) K a
          (eq14ConcentricPhysicalSubcube h k q') η x := by
  let L := q * h
  let c := eq14PhysicalPeriodTranslate h k
  let M := eq14ConcentricPhysicalSubcube h k q'
  let I := eq14ConcentricPhysicalSubcube h k q
  let Q := eq14PhysicalPeriodFundamental L c
  let D := Metric.closedBall (0 : PhysicalSpace d) ((q'-q) * h / 4)
  let W := eq14WideWindowPhysicalEnergy L c K a M η
  let v (x : PhysicalSpace d) := ENNReal.ofReal (‖eq14WidePhysicalTorusPolynomial L c K a x‖^2)
  let F := ∫⁻ y in D, η y
  have hL : 0 < L := mul_pos hq₀ hh
  have hQI : Q ⊆ I := eq14_fundamental_subset_concentric_inner h q k
  have hF : F ≤ 1 := (setLIntegral_le_lintegral D η).trans_eq hMass
  have hFfin : F^2 ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by simpa only [one_pow] using pow_le_pow_left' hF 2)
  calc
    _ = F^2 * (∫⁻ x in Q, v x) := by
      rw [show F = (∫⁻ y in D, η y) from rfl, eq14_wide_physical_polynomial_gram hL c K a]
    _ = ∫⁻ x in Q, F^2 * v x :=
      (lintegral_const_mul' _ _ hFfin).symm
    _ ≤ ∫⁻ x in Q, W x := by
      apply lintegral_mono_ae
      have hQ : MeasurableSet Q := by
        unfold Q eq14PhysicalPeriodFundamental
        have hm : MeasurableSet (frequencyCell L (0 : Fin d → ℤ)) := frequencyCell_measurable L 0
        have he : c +ᵥ frequencyCell L (0 : Fin d → ℤ) =
            (fun x : PhysicalSpace d => x-c) ⁻¹' frequencyCell L 0 := by
          ext x
          exact eq14_mem_translated_aperture _ _ _
        rw [he]
        exact hm.preimage (measurable_id.sub measurable_const)
      filter_upwards [ae_restrict_mem hQ] with x hx
      have hPl : F ≤ eq14PositiveSpatialConvolution M η x :=
        eq14_positive_physical_convolution_plateau h k hh hq η (hQI hx)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left' hPl 2) zero_le
    _ ≤ _ := lintegral_mono' (Measure.restrict_mono_set _ hQI) le_rfl

end C181Broader
