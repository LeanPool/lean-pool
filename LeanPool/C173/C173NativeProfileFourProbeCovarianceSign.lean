/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringOUBridgeKernel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Positivity of the compactly supported physical OU probe kernel -/
@[expose] public section
noncomputable section
namespace C173.Call47

open C173.SpringBridge

private theorem decay_sq_defect {α x y : ℝ} (hα : 0 ≤ α) (hxy : x ≤ y) :
    0 ≤ 1-brightOUDecay α x y^2 := by
  have h : brightOUDecay α x y ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (sub_nonneg.mpr hxy))
  exact sub_nonneg.mpr (by
    simpa only [brightOUDecay, one_pow] using pow_le_pow_left₀ (Real.exp_nonneg _) h 2)

/-- The three-date bridge covariance on its rising half is a product of
the original variance rate, the physical decay, and two nonnegative
interval defects. -/
theorem nativeProfile_bridge_covariance_left {α T a b c t : ℝ}
    (hat : a ≤ t) (htb : t ≤ b) (hbc : b ≤ c) :
    brightBridgeCovariance α T a b c t =
      (T/α)*16*brightOUDecay α t b*(1-brightOUDecay α a t^2)*(1-brightOUDecay α b c^2) := by
  rw [brightBridgeCovariance,bright_innovation_covariance_before α T hbc htb,mul_zero,sub_zero]
  have h : brightInnovationCovariance α T a b t =
      (T/α)*16*brightOUDecay α t b*(1-brightOUDecay α a t^2) := by
    unfold brightInnovationCovariance brightOUCovariance
    rw [abs_of_nonpos (sub_nonpos.mpr htb),abs_of_nonneg (sub_nonneg.mpr hat),
      ← bright_decay_mul α a t b]
    have he : Real.exp (-α * -(t-b)) = brightOUDecay α t b := by
      unfold brightOUDecay
      congr 1
      ring
    rw [he,show Real.exp (-α*(t-a)) = brightOUDecay α a t from rfl]
    ring
  rw [h]
  ring

/-- The analogous product on the falling half of the exact physical OU
bridge covariance. Endpoint covariance is exactly zero without clipping. -/
theorem nativeProfile_bridge_covariance_right {α T a b c t : ℝ}
    (hab : a ≤ b) (hbt : b ≤ t) (htc : t ≤ c) :
    brightBridgeCovariance α T a b c t =
      (T/α)*16*(1-brightOUDecay α a b^2)*brightOUDecay α b t*(1-brightOUDecay α t c^2) := by
  rw [brightBridgeCovariance,bright_innovation_covariance_after α T hab hbt]
  have h : brightInnovationCovariance α T b c t =
      (T/α)*16*brightOUDecay α t c-brightOUDecay α b c*((T/α)*16*brightOUDecay α b t) := by
    unfold brightInnovationCovariance brightOUCovariance
    rw [abs_of_nonpos (sub_nonpos.mpr htc),abs_of_nonneg (sub_nonneg.mpr hbt)]
    have he : Real.exp (-α * -(t-c)) = brightOUDecay α t c := by
      unfold brightOUDecay
      congr 1
      ring
    rw [he]
    rfl
  rw [h,← bright_decay_mul α b t c]
  ring

/-- The literal three-date covariance profile is nonnegative on the
whole physical interval and outside it. Its strict midpoint positivity
is the already checked measured bridge identity. -/
theorem nativeProfile_bridge_covariance_nonneg {α T a b c t : ℝ}
    (hα : 0 < α) (hT : 0 ≤ T) (hab : a ≤ b) (hbc : b ≤ c) :
    0 ≤ brightBridgeCovariance α T a b c t := by
  by_cases ha : t ≤ a
  · rw [bright_bridge_covariance_before α T hab hbc ha]
  by_cases hc : c ≤ t
  · rw [bright_bridge_covariance_after α T hab hbc hc]
  rcases le_total t b with hb | hb
  · rw [nativeProfile_bridge_covariance_left (le_of_not_ge ha) hb hbc]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hT hα.le) (by norm_num))
      (Real.exp_nonneg _)) (decay_sq_defect hα.le (le_of_not_ge ha))) (decay_sq_defect hα.le hbc)
  · rw [nativeProfile_bridge_covariance_right hab hb (le_of_not_ge hc)]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hT hα.le) (by norm_num))
      (decay_sq_defect hα.le hab)) (Real.exp_nonneg _)) (decay_sq_defect hα.le (le_of_not_ge hc))

end C173.Call47
