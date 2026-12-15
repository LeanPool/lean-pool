/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Error budgets for the polynomial and logarithmic factors in the cost tests. -/

public section

open Filter Set
open scoped Topology

namespace FPPCurvature

/-- Absorb the square root of the transverse size into a linear size term. -/
theorem profileCost_sqrt_budget {A d B v : ℝ} (hd : 0 < d) (hB : 0 ≤ B) :
    A * v ^ 2 * Real.sqrt B ≤ d * B + (A ^ 2 / (4 * d)) * v ^ 4 := by
  have hh := sq_nonneg (2 * d * Real.sqrt B - A * v ^ 2)
  apply le_of_mul_le_mul_left _ (show 0 < 4 * d by positivity)
  have he : 4 * d * (A ^ 2 / (4 * d) * v ^ 4) = A ^ 2 * v ^ 4 := by field_simp
  rw [mul_add, he]
  nlinarith only [hh, congrArg (fun x : ℝ => (4 * d ^ 2) * x) (Real.sq_sqrt hB)]

/-- The passage-time fluctuation can pay a small linear cost in the displacement. -/
theorem profileCost_concentration_budget {A d D v : ℝ} (hd : 0 < d)
    (hD : 0 ≤ D) (hv : 0 ≤ v) :
    A * (Real.sqrt (D * v) + v) ≤ d * D + (A + A ^ 2 / (4 * d)) * v := by
  have hh := sq_nonneg (2 * d * Real.sqrt D - A * Real.sqrt v)
  rw [Real.sqrt_mul hD]
  apply le_of_mul_le_mul_left _ (show 0 < 4 * d by positivity)
  have he : 4 * d * (A + A ^ 2 / (4 * d)) = 4 * d * A + A ^ 2 := by field_simp
  rw [mul_add (4 * d) (d * D), ← mul_assoc (4 * d) (A + A ^ 2 / (4 * d)) v, he]
  nlinarith only [hh, congrArg (fun x : ℝ => (4 * d ^ 2) * x) (Real.sq_sqrt hD),
    congrArg (fun x : ℝ => A ^ 2 * x) (Real.sq_sqrt hv)]

/-- A fixed power of the logarithm of the time scale is bounded by its quarter power. -/
theorem profileCost_log_pow_le_quarter {p : ℝ} (hp : 0 < p) :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℝ, 1 ≤ s →
      (1 + Real.log s) ^ p ≤ B * s ^ (1 / 4 : ℝ) := by
  let r := 1 / (4 * p)
  have hr : 0 < r := by dsimp [r]; positivity
  have hrp : r * p = 1 / 4 := by dsimp [r]; field_simp
  refine ⟨(1 + r⁻¹) ^ p, Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  intro s hs
  have hs₀ := zero_lt_one.trans_le hs
  have hsp : 1 ≤ s ^ r := Real.one_le_rpow hs hr.le
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hs₀ r)
  rw [Real.log_rpow hs₀] at hlog
  have hlog' : Real.log s ≤ r⁻¹ * s ^ r := by
    have hh := (le_div_iff₀ hr).mpr (show Real.log s * r ≤ s ^ r by linarith only [hlog])
    rwa [div_eq_inv_mul] at hh
  have hl : 1 + Real.log s ≤ (1 + r⁻¹) * s ^ r := by
    linarith only [hsp, hlog', show (1 + r⁻¹) * s ^ r = s ^ r + r⁻¹ * s ^ r by ring]
  exact (Real.rpow_le_rpow (by linarith only [Real.log_nonneg hs]) hl hp.le).trans_eq (by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hs₀.le _), ← Real.rpow_mul hs₀.le, hrp])

/-- Raise the logarithmically enlarged test parameter and transfer the time factor to the cost
scale.
-/
theorem profileCost_raw_budget {A c p : ℝ} (hA : 0 < A) (hc : 0 < c) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s z H q v : ℝ}, 1 ≤ s → 1 ≤ z → 1 ≤ H → 0 ≤ v →
      c * s ^ (1 / 4 : ℝ) ≤ q → v ≤ A * (z + Real.log H) * (1 + Real.log s) →
      v ^ p ≤ C * (z + Real.log H) ^ p * q := by
  obtain ⟨B, hB, hB'⟩ := profileCost_log_pow_le_quarter hp
  refine ⟨A ^ p * B / c, by positivity, ?_⟩
  intro s z H q v hs hz hH hv hq hex
  have hH₀ := Real.log_nonneg hH
  have hs₀ := Real.log_nonneg hs
  have hzc : 0 < z + Real.log H := by linarith only [hz, hH₀]
  have hle : B * s ^ (1 / 4 : ℝ) ≤ B / c * q := by
    calc
      _ = (B / c) * (c * s ^ (1 / 4 : ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hq (by positivity)
  calc
    _ ≤ (A * (z + Real.log H) * (1 + Real.log s)) ^ p := Real.rpow_le_rpow hv hex hp.le
    _ = (A ^ p * (z + Real.log H) ^ p) * (1 + Real.log s) ^ p := by
      rw [Real.mul_rpow (by positivity) (by linarith only [hs₀]), Real.mul_rpow hA.le hzc.le]
    _ ≤ (A ^ p * (z + Real.log H) ^ p) * (B / c * q) :=
      mul_le_mul_of_nonneg_left ((hB' s hs).trans hle) (by positivity)
    _ = _ := by ring

/-- Reparametrization of stretched exponential tests by a level with an exponential tail. -/
theorem profileCost_stretched_parameter {c θ : ℝ} (hc : 0 < c) (hθ : 0 < θ) :
    ∃ A p : ℝ, 0 < A ∧ 0 < p ∧ ∀ v : ℝ, 1 ≤ v →
      1 ≤ A * v ^ p ∧ v ≤ c * (A * v ^ p) ^ θ := by
  let d := min 1 c
  have hd : 0 < d := lt_min one_pos hc
  have hd₁ : d ≤ 1 := min_le_left _ _
  have hdc : d ≤ c := min_le_right _ _
  let p := θ⁻¹
  have hp : 0 < p := inv_pos.mpr hθ
  refine ⟨(d⁻¹) ^ p, p, by positivity, hp, ?_⟩
  intro v hv
  have hvd : 1 ≤ d⁻¹ * v := by
    rw [← div_eq_inv_mul, le_div_iff₀ hd, one_mul]
    exact hd₁.trans hv
  rw [← Real.mul_rpow (inv_nonneg.mpr hd.le) (zero_le_one.trans hv)]
  refine ⟨Real.one_le_rpow hvd hp.le, ?_⟩
  rw [← Real.rpow_mul (zero_le_one.trans hvd), show p * θ = 1 by
    exact inv_mul_cancel₀ hθ.ne', Real.rpow_one, mul_comm d⁻¹ v, ← div_eq_mul_inv]
  calc
    v = d * (v / d) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hdc (div_nonneg (zero_le_one.trans hv) hd.le)

end FPPCurvature
