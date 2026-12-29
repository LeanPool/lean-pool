/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Record.Defs
import LeanPool.FPPFluctuations.Record.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Compact

/-!
# Records from strict increases of the normalized envelope

The continuous normalized scale attains its maximum on each compact interval of lengths.
A strict increase in the normalized envelope locates a maximizer beyond the earlier endpoint.
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Topology Set
open FPPFluctuations.Record
open scoped ENNReal

namespace FPPFluctuations.Many

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem continuousOn_qScale_Icc (X : Setting.{u} 1) {M : ℝ} (hM : X.IsUpperBound M)
    (t : ℝ) : ContinuousOn (qScale X) (Icc 1 t) := by
  obtain ⟨C, hC⟩ := abs_qScale_sub_le X hM
  have hLip : LipschitzOnWith ⟨max C 0, le_max_right _ _⟩ (qScale X) (Icc 1 t) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    simp only [Real.dist_eq]
    exact (hC x y hx.1 hy.1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  exact hLip.continuousOn

private theorem envelope_div_eq_max (X : Setting.{u} 1) {s : ℝ} (hs : 1 ≤ s) :
    envelope X s / s ^ rhoExp =
      max 1 (⨆ v : Icc (1 : ℝ) s, qScale X v / (v : ℝ) ^ rhoExp) := by
  have hp := Real.rpow_pos_of_pos (zero_lt_one.trans_le hs) rhoExp
  rw [envelope, mul_comm, mul_div_cancel_right₀ _ hp.ne']

/-- A strict increase of `R(t)/t^ρ` on `[s, t]` forces a record in `(s, t]` (l.494, l.445, l.348).
-/
theorem exists_isRecord_of_lt (X : Setting.{u} 1) {M : ℝ} (hM : X.IsUpperBound M) {s t : ℝ}
    (hs : 1 ≤ s) (hst : s ≤ t) (hlt : envelope X s / s ^ rhoExp < envelope X t / t ^ rhoExp) :
    ∃ u : ℝ, s < u ∧ u ≤ t ∧ IsRecord X u := by
  let f (v : ℝ) := qScale X v / v ^ rhoExp
  have hp (v : ℝ) (hv : 1 ≤ v) : 0 < v ^ rhoExp :=
    Real.rpow_pos_of_pos (zero_lt_one.trans_le hv) _
  have hcont : ContinuousOn f (Icc 1 t) :=
    (continuousOn_qScale_Icc X hM t).div
      (Real.continuous_rpow_const (by norm_num [rhoExp])).continuousOn
      (fun v hv => (hp v hv.1).ne')
  have ht := hs.trans hst
  obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨1, le_rfl, ht⟩ hcont
  have hsup (w : ℝ) (hw : 1 ≤ w) (hwt : w ≤ t) :
      (⨆ x : Icc (1 : ℝ) w, f x) ≤ f v := by
    have : Nonempty (Icc (1 : ℝ) w) := ⟨⟨1, le_rfl, hw⟩⟩
    exact ciSup_le fun x => hmax ⟨x.property.1, x.property.2.trans hwt⟩
  have hs₁ : 1 ≤ envelope X s / s ^ rhoExp := by
    rw [envelope_div_eq_max X hs]
    exact le_max_left _ _
  have hltmax : envelope X s / s ^ rhoExp < max 1 (f v) := by
    rw [envelope_div_eq_max X ht] at hlt
    exact hlt.trans_le (max_le_max le_rfl (hsup t ht le_rfl))
  have hltv : envelope X s / s ^ rhoExp < f v :=
    (lt_max_iff.mp hltmax).resolve_left (not_lt_of_ge hs₁)
  have hsv : s < v := by
    by_contra! hvs
    have hbound := (trialScale_envelope X hs).2.2 v hv.1 hvs
    rw [trialQ, Real.div_rpow (zero_lt_one.trans_le hv.1).le (zero_lt_one.trans_le hs).le,
      div_mul_eq_mul_div, mul_comm (v ^ rhoExp), ← div_mul_eq_mul_div] at hbound
    exact (not_le_of_gt hltv) ((div_le_iff₀ (hp v hv.1)).mpr hbound)
  refine ⟨v, hsv, hv.2, hv.1, le_antisymm (qScale_le_envelope X hv.1) ?_⟩
  have hbound : envelope X v / v ^ rhoExp ≤ f v := by
    rw [envelope_div_eq_max X hv.1]
    exact max_le (hs₁.trans hltv.le) (hsup v hv.1 hv.2)
  exact (div_le_div_iff_of_pos_right (hp v hv.1)).mp hbound

end FPPFluctuations.Many
