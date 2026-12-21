/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Rates in the Lindeberg exchange of Dauvergne–Zhang

Elementary limits and the bookkeeping identity behind the proof of DZ Proposition 3.8: with the
tail level `M = (2/c)(-log h)` of Lemma 3.10, one exchange over a time step `h` costs
`h · exchangeRate h`, and `exchangeRate h → 0` as `h ↓ 0`.
-/

public section

open Filter Set Real
open scoped Topology

namespace KPZIdentification.DZ

theorem tendsto_rpow_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun h : ℝ => h ^ r) (𝓝[>] 0) (𝓝 0) := by
  have := (Real.continuous_rpow_const hr.le).tendsto 0
  rw [Real.zero_rpow hr.ne'] at this
  exact this.mono_left nhdsWithin_le_nhds

theorem tendsto_neg_log_mul_rpow_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun h : ℝ => -Real.log h * h ^ r) (𝓝[>] 0) (𝓝 0) := by
  simpa [neg_mul] using (tendsto_log_mul_rpow_nhdsGT_zero hr).neg

theorem tendsto_one_sub_log_mul_rpow_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun h : ℝ => (1 - Real.log h) * h ^ r) (𝓝[>] 0) (𝓝 0) := by
  have := (tendsto_rpow_nhdsGT_zero hr).add (tendsto_neg_log_mul_rpow_nhdsGT_zero hr)
  rw [add_zero] at this
  exact this.congr fun h => by ring

theorem tendsto_one_sub_log_sq_mul_rpow_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun h : ℝ => (1 - Real.log h) ^ 2 * h ^ r) (𝓝[>] 0) (𝓝 0) := by
  have := (tendsto_one_sub_log_mul_rpow_nhdsGT_zero (half_pos hr)).pow 2
  rw [zero_pow two_ne_zero] at this
  refine this.congr' (eventually_mem_nhdsWithin.mono fun h (hh : 0 < h) => ?_)
  rw [mul_pow, ← Real.rpow_mul_natCast hh.le]
  congr 2
  push_cast
  ring

/-- The cost rate of one exchange step. -/
@[expose] noncomputable def exchangeRate (L c C : ℝ) (k : ℕ) (Ct δ h : ℝ) : ℝ :=
  L * (2 / c) * C * (-Real.log h * h ^ (δ / 2)) * ((1 - Real.log h) ^ 2 * h ^ (δ / 2)) +
    2 * k * Ct * h

theorem tendsto_exchangeRate (L c C : ℝ) (k : ℕ) (Ct : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (exchangeRate L c C k Ct δ) (𝓝[>] 0) (𝓝 0) := by
  have h1 := ((tendsto_neg_log_mul_rpow_nhdsGT_zero (half_pos hδ)).const_mul
    (L * (2 / c) * C)).mul (tendsto_one_sub_log_sq_mul_rpow_nhdsGT_zero (half_pos hδ))
  have h2 := (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))).const_mul
    (2 * (k : ℝ) * Ct)
  have := h1.add h2
  simp only [mul_zero, add_zero, id] at this
  exact this.congr fun h => by simp only [exchangeRate]

/-- One exchange step costs `h · exchangeRate h` at tail level `M = (2/c)(-log h)`. -/
theorem exchange_cost_eq {L c C : ℝ} (hc : 0 < c) (k : ℕ) (Ct : ℝ) {δ h : ℝ} (hh : 0 < h) :
    L * ((2 / c) * -Real.log h * (1 - Real.log h) ^ 2 * h ^ ((1 : ℝ) / 3)) *
        (C * h ^ ((2 : ℝ) / 3 + δ)) +
      2 * (k * (Ct * Real.exp (-(c * ((2 / c) * -Real.log h))))) =
      h * exchangeRate L c C k Ct δ h := by
  have hexp : Real.exp (-(c * ((2 / c) * -Real.log h))) = h ^ 2 := by
    have : -(c * ((2 / c) * -Real.log h)) = Real.log (h ^ 2) := by
      rw [Real.log_pow]; field_simp; push_cast; ring
    rw [this, Real.exp_log (by positivity)]
  have e1 : h ^ ((1 : ℝ) / 3) * h ^ ((2 : ℝ) / 3 + δ) = h * (h ^ (δ / 2) * h ^ (δ / 2)) := by
    rw [← Real.rpow_add hh, ← Real.rpow_add hh]
    calc h ^ ((1 : ℝ) / 3 + ((2 : ℝ) / 3 + δ)) = h ^ ((1 : ℝ) + (δ / 2 + δ / 2)) := by
          congr 1; ring
      _ = h * h ^ (δ / 2 + δ / 2) := by rw [Real.rpow_add hh, Real.rpow_one]
  rw [hexp, exchangeRate]
  linear_combination (L * (2 / c) * -Real.log h * (1 - Real.log h) ^ 2 * C) * e1

end KPZIdentification.DZ

end
