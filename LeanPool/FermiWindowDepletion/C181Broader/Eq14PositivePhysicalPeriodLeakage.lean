/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14PhysicalMidCubePeriodOverlap
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Eq14 Positive Physical Period Leakage -/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Pointwise

namespace C181Broader

/-- Positive physical convolution 1_M * η at the literal physical point.
The ENNReal form keeps all period-sum interchanges inside Tonelli. -/
@[expose] def eq14PositiveSpatialConvolution {d : ℕ} (M : Set (PhysicalSpace d))
    (η : PhysicalSpace d → ℝ≥0∞) (z : PhysicalSpace d) : ℝ≥0∞ :=
  ∫⁻ y, ((fun y => z-y) ⁻¹' M).indicator η y

private theorem eq14_concentric_subcube_measurable {d : ℕ} (h q : ℝ) (k : Fin d → ℤ) :
    MeasurableSet (eq14ConcentricPhysicalSubcube h k q) :=
  (MeasurableSet.univ_pi (fun _ => measurableSet_Icc)).preimage
    (PiLp.volume_preserving_ofLp (Fin d)).measurable

/-- Exact whole-period positive mass bound for the actual physical cube
convolution. The 2^d counts all copies before averaging over η. -/
theorem eq14_positive_physical_convolution_period_bound {d : ℕ}
    (h : ℝ) (k : Fin d → ℤ) (q : ℝ) {L : ℝ} (hL : 0 < L) (hW : q * h < 2 * L)
    (η : PhysicalSpace d → ℝ≥0∞) (hη : Measurable η) (x : PhysicalSpace d) :
    (∑' j : Fin d → ℤ,
      eq14PositiveSpatialConvolution (eq14ConcentricPhysicalSubcube h k q) η
        (x + eq14PhysicalPeriodTranslate L j)) ≤ (2 : ℝ≥0∞)^d * ∫⁻ y, η y := by
  classical
  let M := eq14ConcentricPhysicalSubcube h k q
  let f (j : Fin d → ℤ) : PhysicalSpace d → ℝ≥0∞ :=
    ((fun y => x + eq14PhysicalPeriodTranslate L j - y) ⁻¹' M).indicator η
  have hM : MeasurableSet M := eq14_concentric_subcube_measurable h q k
  have hF : ∀ j, AEMeasurable (f j) volume := fun j =>
    (hη.indicator (hM.preimage (measurable_const.sub measurable_id))).aemeasurable
  have hPoint (y : PhysicalSpace d) : (∑' j, f j y) ≤ (2 : ℝ≥0∞)^d * η y := by
    let T : Set (Fin d → ℤ) := {j | x + eq14PhysicalPeriodTranslate L j - y ∈ M}
    obtain ⟨ht, hCard⟩ := eq14_mid_cube_period_overlap_card h k q hL hW x y
    let : Fintype T := ht
    have hEq : (fun j => f j y) = T.indicator (fun _ => η y) := by
      funext j
      simp only [f, T, indicator_apply, mem_preimage, mem_ofPred_eq]
    rw [hEq, ← tsum_subtype, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (show (Fintype.card T : ℝ≥0∞) ≤ (2 : ℝ≥0∞)^d by exact_mod_cast hCard) (zero_le)
  change (∑' j, ∫⁻ y, f j y) ≤ _
  rw [← lintegral_tsum hF, ← lintegral_const_mul _ hη]
  exact lintegral_mono hPoint

/-- Actual leakage over every period copy outside the outer cube D.
The same positive η is used; only displacements outside the true collar
can reach Dᶜ, so the bound is a tail-mass bound, not a pointwise envelope. -/
theorem eq14_positive_physical_convolution_period_tail {d : ℕ}
    (h : ℝ) (k : Fin d → ℤ) {q q' L : ℝ} (hh : 0 < h) (hq : q < q')
    (hL : 0 < L) (hW : q * h < 2 * L)
    (η : PhysicalSpace d → ℝ≥0∞) (hη : Measurable η) (x : PhysicalSpace d) :
    (∑' j : {j : Fin d → ℤ // x + eq14PhysicalPeriodTranslate L j ∉ eq14ConcentricPhysicalSubcube
      h k q'},
      eq14PositiveSpatialConvolution (eq14ConcentricPhysicalSubcube h k q) η
        (x + eq14PhysicalPeriodTranslate L j.val)) ≤
      (2 : ℝ≥0∞)^d * ∫⁻ y in (Metric.closedBall (0 : PhysicalSpace d) ((q'-q) * h / 4))ᶜ, η y
        := by
  classical
  let M := eq14ConcentricPhysicalSubcube h k q
  let D := eq14ConcentricPhysicalSubcube h k q'
  let K := Metric.closedBall (0 : PhysicalSpace d) ((q'-q) * h / 4)
  let W := Kᶜ.indicator η
  let B : Set (Fin d → ℤ) := {j | x + eq14PhysicalPeriodTranslate L j ∉ D}
  have hPad : M + K ⊆ D := eq14_concentric_subcube_padded hh hq k
  have hK : MeasurableSet Kᶜ := Metric.isClosed_closedBall.measurableSet.compl
  have hWm : Measurable W := hη.indicator hK
  have hEach (j : B) :
      eq14PositiveSpatialConvolution M η (x + eq14PhysicalPeriodTranslate L j.val) =
      eq14PositiveSpatialConvolution M W (x + eq14PhysicalPeriodTranslate L j.val) := by
    unfold eq14PositiveSpatialConvolution
    apply lintegral_congr
    intro y
    let z := x + eq14PhysicalPeriodTranslate L j.val
    change ((fun v => z-v) ⁻¹' M).indicator η y =
      ((fun v => z-v) ⁻¹' M).indicator W y
    by_cases hy : y ∈ K
    · have hNm : y ∉ (fun v => z-v) ⁻¹' M := by
        intro hyM
        exact j.property (hPad (show z ∈ M + K from ⟨z-y, hyM, y, hy, sub_add_cancel _ _⟩))
      rw [indicator_of_notMem hNm, indicator_of_notMem hNm]
    · change ((fun v => z-v) ⁻¹' M).indicator η y =
        ((fun v => z-v) ⁻¹' M).indicator (Kᶜ.indicator η) y
      by_cases hy' : y ∈ (fun v => z-v) ⁻¹' M
      · rw [indicator_of_mem hy', indicator_of_mem hy', indicator_of_mem (show y ∈ Kᶜ from hy)]
      · rw [indicator_of_notMem hy', indicator_of_notMem hy']
  change (∑' j : B, eq14PositiveSpatialConvolution M η (x + eq14PhysicalPeriodTranslate L j.val))
    ≤ _
  calc
    _ = ∑' j : B, eq14PositiveSpatialConvolution M W (x + eq14PhysicalPeriodTranslate L j.val) :=
      tsum_congr hEach
    _ ≤ ∑' j, eq14PositiveSpatialConvolution M W (x + eq14PhysicalPeriodTranslate L j) := by
      let Z (j : Fin d → ℤ) := eq14PositiveSpatialConvolution M W (x +
        eq14PhysicalPeriodTranslate L j)
      change (∑' j : B, Z j.val) ≤ ∑' j, Z j
      calc
        _ = ∑' j, B.indicator Z j := tsum_subtype B Z
        _ ≤ _ := by
          apply tsum_le_tsum
          intro j
          by_cases hj : j ∈ B
          · rw [indicator_of_mem hj]
          · rw [indicator_of_notMem hj]
            exact zero_le
    _ ≤ (2 : ℝ≥0∞)^d * ∫⁻ y, W y := eq14_positive_physical_convolution_period_bound h k q hL hW W
      hWm x
    _ = _ := by rw [show (∫⁻ y, W y) = ∫⁻ y in Kᶜ, η y from lintegral_indicator hK η]

end C181Broader
