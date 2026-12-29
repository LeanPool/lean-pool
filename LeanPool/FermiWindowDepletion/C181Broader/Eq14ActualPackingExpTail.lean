/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualPhysicalSincTensorTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Eq14 Actual Packing Exp Tail -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace C181Broader

/-- The actual integer-power sinc schedule gives a real-R exponential
rate. An arbitrary fixed positive prefactor is absorbed by a smaller
rate with an explicit eventual bound, not a subsequence of radii. -/
theorem eq14_real_floor_exp_absorb {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop,
      C * ρ^(2*⌊R⌋₊) ≤ Real.exp (-c * R) := by
  let c := -Real.log ρ / 2
  have hc : 0 < c := half_pos (neg_pos.mpr (Real.log_neg hρ hρ₁))
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    eventually_ge_atTop (Real.log (max C 1) / c)] with R hR hRC
  have hf : R < (⌊R⌋₊:ℝ) + 1 := Nat.lt_floor_add_one R
  have hRf : R ≤ (2*⌊R⌋₊:ℕ) := by push_cast; linarith only [hR, hf]
  have hneg := Real.log_neg hρ hρ₁
  have hDecay : ρ^(2*⌊R⌋₊) ≤ Real.exp (Real.log ρ * R) := by
    calc
      _ = Real.exp (((2*⌊R⌋₊:ℕ) : ℝ) * Real.log ρ) := by rw [Real.exp_natCast_mul, Real.exp_log hρ]
      _ ≤ _ := Real.exp_le_exp.mpr (by
        simpa only [mul_comm R (Real.log ρ)] using mul_le_mul_of_nonpos_right hRf hneg.le)
  have hC₁ : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hCb : C ≤ Real.exp (c * R) := by
    calc
      C ≤ max C 1 := le_max_left _ _
      _ = Real.exp (Real.log (max C 1)) := (Real.exp_log hC₁).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have h := (div_le_iff₀ hc).mp hRC
        simpa only [mul_comm R c] using h)
  calc
    _ ≤ C * Real.exp (Real.log ρ * R) := mul_le_mul_of_nonneg_left hDecay hC
    _ ≤ Real.exp (c * R) * Real.exp (Real.log ρ * R) :=
      mul_le_mul_of_nonneg_right hCb (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [c]; ring

/-- A native outside-collar loss with any fixed positive multiplier,
including the period-copy factor and a safety factor for the number of
physical cubes. All sufficiently large positive *real* radii are covered. -/
theorem eq14_actual_sinc_collar_exp_tail {d : ℕ} {b χ C : ℝ}
    (hb : 0 < b) (hχ : 0 < χ) (hC : 0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop,
      ENNReal.ofReal C * (∫⁻ y in (Metric.closedBall (0 : PhysicalSpace d) (χ * R))ᶜ,
        ENNReal.ofReal (eq14RealRadiusSincTensor b R y)) ≤ ENNReal.ofReal (Real.exp (-c * R)) := by
  obtain ⟨C₀, ρ, hC₀, hρ, hρ₁, hTail⟩ := eq14_real_radius_sinc_tensor_lintegral_tail (d:=d) hb hχ
  obtain ⟨c, hc, hExp⟩ := eq14_real_floor_exp_absorb
    (mul_nonneg (mul_nonneg hC (Nat.cast_nonneg d)) hC₀) hρ hρ₁
  refine ⟨c, hc, ?_⟩
  filter_upwards [hExp, eventually_ge_atTop (1 : ℝ)] with R he hR
  refine (mul_le_mul_of_nonneg_left (hTail hR) zero_le).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (mul_nonneg hC (Nat.cast_nonneg d))]
  exact ENNReal.ofReal_le_ofReal (by simpa only [mul_assoc] using he)

end C181Broader
