/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Response.Mean

/-! # Monotonicity and integrability of the response functions -/

public section

namespace Lieb.Response
open Real MeasureTheory Set

variable {u v c d q r : ℝ}

theorem f_mono (hu : 0 ≤ u) (hv : u ≤ v) : f u ≤ f v := by
  unfold f
  split_ifs with h k k
  · gcongr
  · have hq : 303/1000*u+21/1000*u^2 ≤ 303/1000*2+21/1000*(2:ℝ)^2 := by gcongr
    linarith [log_nonneg (show 1 ≤ v/2 by linarith)]
  · linarith
  · exact add_le_add_right (log_le_log (by linarith) (by linarith)) _

theorem f_le (hu : 0 ≤ u) : f u ≤ u := by
  unfold f
  split
  · nlinarith
  · linarith [log_le_sub_one_of_pos (show 0 < u/2 by linarith)]

theorem g_pos (u : ℝ) : 0 ≤ g u := by unfold g; split <;> linarith

theorem g_anti (hv : u ≤ v) : g v ≤ g u := by unfold g; split_ifs <;> linarith

theorem mean_ψ (hc : 0 ≤ c) (hu : 0 ≤ u) :
    Mean (fun x => max (f (u*x)-c) 0) (ψ c u) := by
  refine ⟨(Mean.linear.mul u).integrable.mono' ?_ ?_, rfl⟩
  · have hf : Measurable f := by unfold f; apply Measurable.ite measurableSet_Iic <;> fun_prop
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (max_le ((sub_le_self _ hc).trans (f_le (by positivity)))
      (by positivity)) (exp_pos _).le

theorem mean_Δ (hq : 0 < q) (u : ℝ) :
    Mean (fun x => max (D-g (u*x)/q) 0) (Δ q u) := by
  refine ⟨(Mean.const D).integrable.mono' ?_ ?_, rfl⟩
  · have hg : Measurable g := by unfold g; apply Measurable.ite measurableSet_Iio <;> fun_prop
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (max_le (sub_le_self _ (div_nonneg (g_pos _) hq.le)) (by norm_num [D])) (exp_pos _).le

theorem ψ_nonneg (c u : ℝ) : 0 ≤ ψ c u :=
  integral_nonneg (fun _ => by positivity)

theorem Δ_nonneg (q u : ℝ) : 0 ≤ Δ q u :=
  integral_nonneg (fun _ => by positivity)

theorem Δ_le (hq : 0 < q) (u : ℝ) : Δ q u ≤ D := by
  apply (mean_Δ hq u).mono (Mean.const D)
  exact fun _ _ => max_le (sub_le_self _ (div_nonneg (g_pos _) hq.le)) (by norm_num [D])

theorem ψ_mono (hc : 0 ≤ c) (hd : c ≤ d) (hu : 0 ≤ u) (hv : u ≤ v) :
    ψ d u ≤ ψ c v := by
  apply (mean_ψ (hc.trans hd) hu).mono (mean_ψ hc (hu.trans hv))
  intro x hx
  exact max_le_max (sub_le_sub (f_mono (by positivity)
    (mul_le_mul_of_nonneg_right hv hx.le)) hd) le_rfl

theorem Δ_mono (hq : 0 < q) (hr : q ≤ r) (hv : u ≤ v) : Δ q u ≤ Δ r v := by
  apply (mean_Δ hq u).mono (mean_Δ (hq.trans_le hr) v)
  intro x hx
  apply max_le_max _ le_rfl
  apply sub_le_sub_left
  exact (div_le_div_of_nonneg_right (g_anti (mul_le_mul_of_nonneg_right hv hx.le))
    (hq.le.trans hr)).trans (div_le_div_of_nonneg_left (g_pos _) hq hr)

end Lieb.Response
