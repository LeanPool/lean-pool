/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.Sinusoids
public import LeanPool.SignalProcessingLib.Signals.PeriodicPower
public import LeanPool.SignalProcessingLib.Signals.EnergyTransforms
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Power of real sinusoids

A nonconstant continuous cosine has mean square one half. On an integer grid
the frequencies in `πℤ` are exceptional. For all other frequencies a telescoping
identity controls the error on every finite block, including irrational frequencies.
-/

@[expose] public section

namespace SignalProcessingLib

open Real Filter MeasureTheory
open scoped Topology

noncomputable section

theorem ctCosine_power {ω : ℝ} (hω : ω ≠ 0) (φ : ℝ) :
    HasCTPower (ctCosine ω φ) (1 / 2) := by
  let T := 2 * π / |ω|
  have hp : 0 < T := by unfold T; positivity
  have hper : Function.Periodic (ctCosine ω φ) T := (fundamentalPeriod_ctCosine hω φ).2.1
  have hs : IntervalIntegrable (fun t => ‖ctCosine ω φ t‖ ^ 2) volume 0 T := by
    apply Continuous.intervalIntegrable
    unfold ctCosine
    fun_prop
  obtain ⟨k, hk⟩ := (periodic_ctTone_iff ω T).mp ((periodic_ctCosine_iff hω φ T).mp hper)
  have he : ctPeriodEnergy (ctCosine ω φ) T = T / 2 := by
    simp only [ctPeriodEnergy, ctCosine, Real.norm_eq_abs, sq_abs]
    rw [intervalIntegral.integral_comp_mul_add (fun x => cos x ^ 2) hω φ, integral_cos_sq,
      mul_zero, zero_add, add_comm (ω * T) φ, hk, cos_add_int_mul_two_pi,
      sin_add_int_mul_two_pi, ← hk, smul_eq_mul]
    field_simp
    ring
  have hh := ctPower_of_periodic hper hp hs
  rw [he, show T / 2 / T = 1 / 2 by field_simp] at hh
  exact hh

theorem ctCosine_dc_power (φ : ℝ) :
    HasCTPower (ctCosine 0 φ) (cos φ ^ 2) := by
  have he : ∀ t, ‖ctCosine 0 φ t‖ = |cos φ| := by simp [ctCosine]
  simpa only [sq_abs] using ctPower_of_constant_norm he

/-- When the angular increment is a multiple of π the squared samples are constant. -/
theorem dtCosine_resonant_power {Ω : ℝ} (hΩ : sin Ω = 0) (φ : ℝ) :
    HasDTPower (dtCosine Ω φ) (cos φ ^ 2) := by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hΩ
  have he (n : ℤ) : ‖dtCosine Ω φ n‖ = |cos φ| := by
    have hn : Ω * n = ((k * n : ℤ) : ℝ) * π := by rw [← hk, Int.cast_mul]; ring
    rw [dtCosine, ctCosine, hn, cos_add, sin_int_mul_pi, cos_int_mul_pi, zero_mul, sub_zero,
      Real.norm_eq_abs, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  simpa only [sq_abs] using dtPower_of_constant_norm he

private def sineBoundary (Ω φ : ℝ) (n : ℤ) := sin (2 * (Ω * n + φ) - Ω)

private theorem cosine_difference (Ω φ : ℝ) (n : ℤ) :
    sineBoundary Ω φ (n + 1) - sineBoundary Ω φ n =
      4 * sin Ω * (‖dtCosine Ω φ n‖ ^ 2 - 1 / 2) := by
  simp only [sineBoundary, dtCosine, ctCosine, Real.norm_eq_abs, sq_abs, Int.cast_add, Int.cast_one]
  rw [show 2 * (Ω * (n + 1 : ℝ) + φ) - Ω = 2 * (Ω * n + φ) + Ω by ring,
    sin_add, sin_sub, cos_two_mul]
  ring

/-- Exact endpoint correction for a discrete cosine over a block of arbitrary length. -/
theorem dtCosine_block_identity (Ω φ : ℝ) (a : ℤ) (m : ℕ) :
    4 * sin Ω * (dtBlockEnergy (dtCosine Ω φ) a m - m / 2) =
      sin (2 * (Ω * (a + m : ℤ) + φ) - Ω) - sin (2 * (Ω * a + φ) - Ω) := by
  change _ = sineBoundary Ω φ (a + m) - sineBoundary Ω φ a
  induction m with
  | zero => simp [dtBlockEnergy]
  | succ m ih =>
    rw [dtBlockEnergy_add, Nat.cast_succ, Nat.cast_succ, ← add_assoc a]
    have hone : dtBlockEnergy (dtCosine Ω φ) (a + m) 1 = ‖dtCosine Ω φ (a + m)‖ ^ 2 := by
      simp [dtBlockEnergy]
    rw [hone]
    linarith [cosine_difference Ω φ (a + m)]

/-- The boundary term yields an error bound independent of phase and starting time. -/
theorem dtCosine_block_error {Ω : ℝ} (hΩ : sin Ω ≠ 0) (φ : ℝ) (a : ℤ) {m : ℕ} (hm : 0 < m) :
    |dtBlockEnergy (dtCosine Ω φ) a m / m - 1 / 2| ≤ (1 / (2 * |sin Ω|)) / m := by
  have h : |4 * sin Ω * (dtBlockEnergy (dtCosine Ω φ) a m - m / 2)| ≤ 2 := by
    rw [dtCosine_block_identity]
    exact (abs_sub _ _).trans ((add_le_add (abs_sin_le_one _) (abs_sin_le_one _)).trans
      (by norm_num))
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [show dtBlockEnergy (dtCosine Ω φ) a m / m - 1 / 2 =
      (dtBlockEnergy (dtCosine Ω φ) a m - m / 2) / m by field_simp,
    abs_div, abs_of_pos hm', div_le_div_iff_of_pos_right hm',
    le_div_iff₀ (by positivity)]
  linarith

/-- No rationality assumption on the frequency is needed for the power limit. -/
theorem dtCosine_power {Ω : ℝ} (hΩ : sin Ω ≠ 0) (φ : ℝ) :
    HasDTPower (dtCosine Ω φ) (1 / 2) := by
  have hl : Tendsto (fun N : ℕ => 2 * (N : ℝ) + 1) atTop atTop := by
    apply tendsto_atTop_mono (f := fun N : ℕ => (N : ℝ)) _ tendsto_natCast_atTop_atTop
    intro N
    linarith [Nat.cast_nonneg (α := ℝ) N]
  rw [HasDTPower, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := 1 / (2 * |sin Ω|))).div_atTop hl)
  filter_upwards with N
  rw [Real.norm_eq_abs, dtWindowEnergy_eq_block]
  simpa using dtCosine_block_error hΩ φ (-(N : ℤ)) (m := 2 * N + 1) (by omega)

end

end SignalProcessingLib
