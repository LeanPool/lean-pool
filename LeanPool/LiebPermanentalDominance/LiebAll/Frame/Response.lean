/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The response function for the frame multiplier -/

public section

namespace Lieb.Frame
open Filter Set Topology
variable {r s x : ℝ}

/-- The clipped rational response that equals one below the row threshold. -/
@[expose] noncomputable def response (r s x : ℝ) := s / (s + max (x-r) 0)

/-- The integrated row response with initial value zero. -/
@[expose] noncomputable def potential (r s x : ℝ) := ∫ t in (0:ℝ)..x, response r s t

theorem response_pos (r x : ℝ) (hs : 0 < s) : 0 < response r s x := by
  unfold response; positivity

theorem response_le (r x : ℝ) (hs : 0 < s) : response r s x ≤ 1 := by
  rw [response, div_le_one (by positivity)]
  exact le_add_of_nonneg_right (le_max_right _ _)

theorem response_cases (r x : ℝ) (hs : 0 < s) :
    (response r s x = 1 ∧ x ≤ r) ∨
    x * response r s x = s - (s-r) * response r s x := by
  by_cases h : x ≤ r
  · left; exact ⟨by rw [response, max_eq_right (sub_nonpos.mpr h), add_zero, div_self hs.ne'], h⟩
  · right
    have hx : 0 < x-r := sub_pos.mpr (lt_of_not_ge h)
    rw [response, max_eq_left hx.le]
    field_simp
    ring

theorem response_cap (hr : r ≤ s) (hs : 0 < s) (x : ℝ) :
    response r s x * x ≤ s := by
  rw [mul_comm]
  rcases response_cases r x hs with h|h
  · rw [h.1, mul_one]; exact h.2.trans hr
  · rw [h]; exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr hr) (response_pos r x hs).le)

theorem continuous_response (r : ℝ) (hs : 0 < s) : Continuous (response r s) := by
  unfold response
  exact continuous_const.div (by fun_prop) (fun t => by positivity)

theorem potential_deriv (r x : ℝ) (hs : 0 < s) :
    HasDerivAt (potential r s) (response r s x) x := by
  have h := continuous_response r hs
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem nonpos_deriv {g : ℝ → ℝ} {v : ℝ} (hd : HasDerivAt g v 0)
    (hg : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ≤ g 0) : v ≤ 0 := by
  apply le_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [hg, self_mem_nhdsWithin] with t ht hp
  rw [zero_add, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hp)) (sub_nonpos.mpr ht)

end Lieb.Frame
