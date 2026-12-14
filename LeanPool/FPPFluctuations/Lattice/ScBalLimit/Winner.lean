/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Integrated comparison of a winning offer with a fixed derivative threshold. -/

public section

namespace FPPLattice

open MeasureTheory Set
open scoped ENNReal

private theorem sc_bal_limit_pointwise_win_error
    {L e γ r x y u v x' : ℝ} (hL : 0 ≤ L) (he : 0 ≤ e) (hγ : 0 ≤ γ)
    (hu : |u| ≤ L) (hv : |v| ≤ L)
    (hx : |x - u| ≤ e) (hy : |y - v| ≤ e) (hx' : |x' - x| ≤ γ)
    (a : Bool) (ha : if a then x ≤ r + γ else r ≤ x + γ) :
    |(if a then x' + y else 0) - (if u < r then u + v else 0)| ≤
      (2 * e + γ) + (Icc (u - (e + γ)) (u + (e + γ))).indicator (fun _ => 2 * L) r := by
  have hb : |u + v| ≤ 2 * L := (abs_add_le ..).trans (by linarith only [hu, hv])
  have hd : |x' + y - (u + v)| ≤ 2 * e + γ := by
    rw [show x' + y - (u + v) = (x' - x) + ((x - u) + (y - v)) by ring]
    exact (abs_add_le ..).trans
      (by linarith only [hx', hx, hy, abs_add_le (x - u) (y - v)])
  by_cases h : r ∈ Icc (u - (e + γ)) (u + (e + γ))
  · rw [indicator_of_mem h]
    cases a
    · by_cases hr : u < r
      · simp only [Bool.false_eq_true, ite_false, hr, ite_true, zero_sub, abs_neg]
        linarith only [hb, he, hγ]
      · simp only [Bool.false_eq_true, ite_false, hr, sub_zero, abs_zero]
        positivity
    · by_cases hr : u < r
      · simp only [ite_true, hr]
        linarith only [hd, hL]
      · simp only [ite_true, hr, ite_false, sub_zero]
        rw [show x' + y = (x' + y - (u + v)) + (u + v) by ring]
        exact (abs_add_le ..).trans (by linarith only [hd, hb])
  · rw [indicator_of_notMem h, add_zero]
    cases a
    · have hnot : ¬u < r := by
        intro hr
        have hle : r ≤ x + γ := ha
        exact h ⟨by linarith only [he, hγ, hr], by linarith only [hle, (abs_le.mp hx).2]⟩
      simp only [Bool.false_eq_true, ite_false, hnot, sub_zero, abs_zero]
      positivity
    · have hlt : u < r := by
        by_contra! hr
        have hge : x ≤ r + γ := ha
        exact h ⟨by linarith only [hge, (abs_le.mp hx).1], by linarith only [he, hγ, hr]⟩
      simpa only [ite_true, hlt] using hd

private theorem sc_bal_limit_setIntegral_indicator_threshold
    {R L u v : ℝ} (hR : L ≤ R) (hu : |u| ≤ L) :
    ∫ r in Ioc (-R) R, (if u < r then u + v else 0) = (R - u) * (u + v) := by
  have h₁ : -R ≤ u := by linarith only [hR, (abs_le.mp hu).1]
  have h₂ : u ≤ R := (abs_le.mp hu).2.trans hR
  have hfun : (fun r : ℝ => if u < r then u + v else 0) = (Ioi u).indicator (fun _ => u + v) := by
    funext r
    simp only [indicator, mem_Ioi]
  rw [hfun, integral_indicator_const _ measurableSet_Ioi, measureReal_restrict_apply
    measurableSet_Ioi]
  rw [show Ioi u ∩ Ioc (-R) R = Ioc u R by
    ext r
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, lt_of_le_of_lt h₁ h.1, h.2⟩⟩,
    Real.volume_real_Ioc_of_le h₂, smul_eq_mul]

/-- Integrating in the uniform lag suppresses any errors in deciding the winning offer
except on an interval whose length is controlled by the derivative approximation. -/
theorem sc_bal_limit_integrated_win_error
    {L R e γ u v : ℝ} (hL : 0 ≤ L) (hR : L ≤ R) (he : 0 ≤ e) (hγ : 0 ≤ γ)
    (hu : |u| ≤ L) (hv : |v| ≤ L)
    (a : ℝ → Bool) (x y x' : ℝ → ℝ)
    (hG : IntegrableOn (fun r => if a r then x' r + y r else 0) (Ioc (-R) R))
    (h : ∀ r ∈ Ioc (-R) R, |x r - u| ≤ e ∧ |y r - v| ≤ e ∧ |x' r - x r| ≤ γ ∧
      (if a r then x r ≤ r + γ else r ≤ x r + γ)) :
    |(∫ r in (-R)..R, if a r then x' r + y r else 0) - (R - u) * (u + v)| ≤
      2 * R * (2 * e + γ) + 4 * L * (e + γ) := by
  have hR₀ := hL.trans hR
  let I := Ioc (-R) R
  let J := Icc (u - (e + γ)) (u + (e + γ))
  let T (r : ℝ) := if u < r then u + v else 0
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hTi : Integrable T (volume.restrict I) := by
    have hm : Measurable T := measurable_const.ite measurableSet_Ioi measurable_const
    refine (integrable_const |u + v|).mono' hm.aestronglyMeasurable (.of_forall fun r => ?_)
    by_cases hr : u < r
    · simp only [T, hr, ite_true, Real.norm_eq_abs, le_refl]
    · simpa only [T, hr, ite_false, norm_zero] using abs_nonneg (u + v)
  have hJ : MeasurableSet J := measurableSet_Icc
  have hbound : ∀ᵐ r ∂(volume : Measure ℝ).restrict I,
      |(if a r then x' r + y r else 0) - T r| ≤
        (2 * e + γ) + J.indicator (fun _ => 2 * L) r := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    exact .of_forall fun r hr => sc_bal_limit_pointwise_win_error hL he hγ hu hv
      (h r hr).1 (h r hr).2.1 (h r hr).2.2.1 (a r) (h r hr).2.2.2
  rw [intervalIntegral.integral_of_le (neg_le_self hR₀),
    ← sc_bal_limit_setIntegral_indicator_threshold hR hu, ← integral_sub hG hTi]
  have hvol : (volume : Measure ℝ).real (J ∩ I) ≤ 2 * (e + γ) := by
    calc
      _ ≤ volume.real J := measureReal_mono inter_subset_left measure_Icc_lt_top.ne
      _ = _ := by
        rw [Real.volume_real_Icc_of_le (by linarith only [he, hγ])]
        ring
  calc
    _ ≤ ∫ r in I, |(if a r then x' r + y r else 0) - T r| :=
      by simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := volume.restrict I)
          (fun r => (if a r then x' r + y r else 0) - T r))
    _ ≤ ∫ r in I, (2 * e + γ) + J.indicator (fun _ => 2 * L) r :=
      integral_mono_ae (hG.sub hTi).norm ((integrable_const _).add ((integrable_const _).indicator
      hJ)) hbound
    _ = (R - -R) * (2 * e + γ) + volume.real (J ∩ I) * (2 * L) := by
      rw [integral_add (integrable_const _) ((integrable_const _).indicator hJ),
        integral_indicator_const _ hJ, measureReal_restrict_apply hJ]
      simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
      rw [Real.volume_real_Ioc_of_le (neg_le_self hR₀)]
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hvol (show 0 ≤ 2 * L by positivity)]

end FPPLattice
