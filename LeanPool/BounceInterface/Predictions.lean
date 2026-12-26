/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.BounceInterface.Bounds
public import LeanPool.BounceInterface.Slab
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Interval predictions for the declared impedance model

For the pressure-balanced model the impedance ratio is the positive square root of the density
contrast. In the temperature-corrected model it is the density contrast times the positive square
root of the temperature ratio. The interval proofs use exact rational bounds for these real roots.

The density contrast and temperature ratio are inputs to the model. For A3667 they use the central
estimates reported by Vikhlinin, Markevitch, and Murray (doi:10.1086/320078).
-/

namespace LeanPool.BounceInterface

public section

/-- The real-valued reflection amplitude as a function of the impedance ratio. -/
noncomputable def realRFromZRatio (z : ℝ) : ℝ := (z - 1) / (z + 1)

/-- The real and rational reflection formulas agree at rational impedances. -/
theorem ratCast_rFromZRatio (z : Rat) : (rFromZRatio z : ℝ) = realRFromZRatio (z : ℝ) := by
  simp [rFromZRatio, realRFromZRatio]

private theorem realRFromZRatio_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    realRFromZRatio a < realRFromZRatio b := by
  unfold realRFromZRatio
  rw [div_lt_div_iff₀ (by linarith : 0 < a + 1) (by linarith : 0 < b + 1)]
  nlinarith

private theorem reflection_interval {contrast scale lo hi lower upper : ℝ}
    (hscale : 0 < scale) (hlo : 0 < lo) (hhi : 0 < hi)
    (hlo_sq : lo ^ 2 < contrast) (hhi_sq : contrast < hi ^ 2)
    (hlower : lower < realRFromZRatio (scale * lo))
    (hupper : realRFromZRatio (scale * hi) < upper) :
    lower < realRFromZRatio (scale * Real.sqrt contrast) ∧
      realRFromZRatio (scale * Real.sqrt contrast) < upper := by
  have hleft := (Real.lt_sqrt hlo.le).2 hlo_sq
  have hright := (Real.sqrt_lt' hhi).2 hhi_sq
  have hroot : 0 < Real.sqrt contrast := hlo.trans hleft
  exact ⟨hlower.trans (realRFromZRatio_lt (mul_pos hscale hlo)
    (mul_lt_mul_of_pos_left hleft hscale)),
    (realRFromZRatio_lt (mul_pos hscale hroot) (mul_lt_mul_of_pos_left hright hscale)).trans hupper⟩

/-- At density contrast 1.90, the pressure-balanced reflection amplitude is in (0.158, 0.160). -/
theorem prediction_contrast_190 :
    158 / 1000 < realRFromZRatio (Real.sqrt (19 / 10)) ∧
      realRFromZRatio (Real.sqrt (19 / 10)) < 160 / 1000 := by
  simpa only [one_mul] using
    (reflection_interval (scale := 1) (lo := 1378 / 1000) (hi := 1379 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [realRFromZRatio]) (by norm_num [realRFromZRatio]) :
      158 / 1000 < realRFromZRatio (1 * Real.sqrt (19 / 10)) ∧
        realRFromZRatio (1 * Real.sqrt (19 / 10)) < 160 / 1000)

/-- At density contrast 3.90, the pressure-balanced reflection amplitude is in (0.327, 0.329). -/
theorem prediction_contrast_390 :
    327 / 1000 < realRFromZRatio (Real.sqrt (39 / 10)) ∧
      realRFromZRatio (Real.sqrt (39 / 10)) < 329 / 1000 := by
  simpa only [one_mul] using
    (reflection_interval (scale := 1) (lo := 1974 / 1000) (hi := 1975 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [realRFromZRatio]) (by norm_num [realRFromZRatio]) :
      327 / 1000 < realRFromZRatio (1 * Real.sqrt (39 / 10)) ∧
        realRFromZRatio (1 * Real.sqrt (39 / 10)) < 329 / 1000)

/-- At density contrast 4.87, the pressure-balanced reflection amplitude is in (0.375, 0.377). -/
theorem prediction_contrast_487 :
    375 / 1000 < realRFromZRatio (Real.sqrt (487 / 100)) ∧
      realRFromZRatio (Real.sqrt (487 / 100)) < 377 / 1000 := by
  simpa only [one_mul] using
    (reflection_interval (scale := 1) (lo := 2206 / 1000) (hi := 2207 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [realRFromZRatio]) (by norm_num [realRFromZRatio]) :
      375 / 1000 < realRFromZRatio (1 * Real.sqrt (487 / 100)) ∧
        realRFromZRatio (1 * Real.sqrt (487 / 100)) < 377 / 1000)

/-- At density contrast 9.86, the pressure-balanced reflection amplitude is in (0.516, 0.518). -/
theorem prediction_contrast_986 :
    516 / 1000 < realRFromZRatio (Real.sqrt (986 / 100)) ∧
      realRFromZRatio (Real.sqrt (986 / 100)) < 518 / 1000 := by
  simpa only [one_mul] using
    (reflection_interval (scale := 1) (lo := 3140 / 1000) (hi := 3141 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [realRFromZRatio]) (by norm_num [realRFromZRatio]) :
      516 / 1000 < realRFromZRatio (1 * Real.sqrt (986 / 100)) ∧
        realRFromZRatio (1 * Real.sqrt (986 / 100)) < 518 / 1000)

/-- At density contrast 12.50, the pressure-balanced reflection amplitude is in (0.558, 0.560). -/
theorem prediction_contrast_1250 :
    558 / 1000 < realRFromZRatio (Real.sqrt (25 / 2)) ∧
      realRFromZRatio (Real.sqrt (25 / 2)) < 560 / 1000 := by
  simpa only [one_mul] using
    (reflection_interval (scale := 1) (lo := 3535 / 1000) (hi := 3536 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [realRFromZRatio]) (by norm_num [realRFromZRatio]) :
      558 / 1000 < realRFromZRatio (1 * Real.sqrt (25 / 2)) ∧
        realRFromZRatio (1 * Real.sqrt (25 / 2)) < 560 / 1000)

/-- In the pressure-balanced model, contrast 3.90 reflects more strongly than contrast 1.90. -/
theorem prediction_ordering :
    realRFromZRatio (Real.sqrt (19 / 10)) < realRFromZRatio (Real.sqrt (39 / 10)) :=
  prediction_contrast_190.2.trans <|
    (by norm_num : (160 : ℝ) / 1000 < 327 / 1000).trans prediction_contrast_390.1

/-- At contrast 3.90, the pressure-balanced model gives reflected energy in (0.106, 0.109). -/
theorem prediction_energy_390 :
    106 / 1000 < realRFromZRatio (Real.sqrt (39 / 10)) ^ 2 ∧
      realRFromZRatio (Real.sqrt (39 / 10)) ^ 2 < 109 / 1000 := by
  have h := prediction_contrast_390
  have hnonneg : 0 ≤ realRFromZRatio (Real.sqrt (39 / 10)) := by linarith [h.1]
  exact ⟨(by norm_num : (106 : ℝ) / 1000 < (327 / 1000) ^ 2).trans
    ((sq_lt_sq₀ (by norm_num) hnonneg).2 h.1),
    ((sq_lt_sq₀ hnonneg (by norm_num)).2 h.2).trans
      (by norm_num : ((329 : ℝ) / 1000) ^ 2 < 109 / 1000)⟩

/-- With contrast 3.90 and temperature ratio 4.1/7.7, the A3667 model amplitude is in
(0.479, 0.481). -/
theorem prediction_a3667 :
    479 / 1000 < realRFromZRatio ((39 / 10) * Real.sqrt (41 / 77)) ∧
      realRFromZRatio ((39 / 10) * Real.sqrt (41 / 77)) < 481 / 1000 :=
  reflection_interval (lo := 729 / 1000) (hi := 731 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [realRFromZRatio]) (by norm_num [realRFromZRatio])

/-- With contrast 1.37 and temperature ratio 2.01/3.45, the RXCJ0352 model amplitude is in
(0.021, 0.023). -/
theorem prediction_rxcj0352 :
    21 / 1000 < realRFromZRatio ((137 / 100) * Real.sqrt (201 / 345)) ∧
      realRFromZRatio ((137 / 100) * Real.sqrt (201 / 345)) < 23 / 1000 :=
  reflection_interval (lo := 763 / 1000) (hi := 764 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [realRFromZRatio]) (by norm_num [realRFromZRatio])

end
end LeanPool.BounceInterface
