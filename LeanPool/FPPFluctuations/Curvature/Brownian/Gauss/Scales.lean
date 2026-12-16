/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scale arithmetic for the accumulated errors in pl:3129–3138. -/

public section

namespace FPPCurvature

theorem gauss_move_error_le {n β Q d B : ℝ} (hn : 1 ≤ n) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 4000) (hQ : 0 < Q) (hd : 0 < d) (hB : 0 < B)
    (hdB : d ≤ B * n ^ (-(1 / 100 : ℝ)) * Q ^ 2) :
    let ε := n ^ (-(3 * β))
    (2 * (n ^ β * Q ^ 2)) / d *
      (d / Q * ε ^ (-(2 : ℝ)) * n ^ (-(20 * β)) + d ^ 2 * (ε * Q) ^ (-(3 : ℝ))) ≤
      (2 + 2 * B) * (n ^ (-β) * Q) := by
  dsimp only
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have he : 0 < n ^ (-(3 * β)) := Real.rpow_pos_of_pos hn₀ _
  have hpow (x : ℝ) (hx : 0 < x) : x ^ (-(3 : ℝ)) = (x ^ (3 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hx.le]
    simpa only [Nat.cast_ofNat] using congrArg Inv.inv (Real.rpow_natCast x 3)
  have hfirst :
      2 * (n ^ β * Q ^ 2) / d * (d / Q * (n ^ (-(3 * β))) ^ (-(2 : ℝ)) * n ^ (-(20 * β))) =
        2 * n ^ (-(13 * β)) * Q := by
    rw [← Real.rpow_mul hn₀.le, show -(3 * β) * -(2 : ℝ) = 6 * β by ring]
    have h : n ^ β * n ^ (6 * β) * n ^ (-(20 * β)) = n ^ (-(13 * β)) := by
      rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀]
      congr 1
      ring
    rw [← h]
    field_simp
  have hsecond :
      2 * (n ^ β * Q ^ 2) / d * (d ^ 2 * (n ^ (-(3 * β)) * Q) ^ (-(3 : ℝ))) =
        2 * n ^ (10 * β) * (d / Q) := by
    rw [Real.mul_rpow he.le hQ.le, ← Real.rpow_mul hn₀.le,
      show -(3 * β) * -(3 : ℝ) = 9 * β by ring, hpow Q hQ]
    have h : n ^ β * n ^ (9 * β) = n ^ (10 * β) := by
      rw [← Real.rpow_add hn₀]
      congr 1
      ring
    rw [← h]
    field_simp
  rw [mul_add, hfirst, hsecond]
  have h₁ : 2 * n ^ (-(13 * β)) * Q ≤ 2 * n ^ (-β) * Q := by
    gcongr
    linarith only [hβ]
  have h₂ : 2 * n ^ (10 * β) * (d / Q) ≤ 2 * B * n ^ (-β) * Q := by
    calc
      _ ≤ 2 * n ^ (10 * β) * (B * n ^ (-(1 / 100 : ℝ)) * Q ^ 2 / Q) := by gcongr
      _ = 2 * B * n ^ (10 * β - 1 / 100) * Q := by
        rw [sub_eq_add_neg, Real.rpow_add hn₀]
        field_simp
      _ ≤ _ := by
        gcongr
        linarith only [hβ']
  linarith only [h₁, h₂, show (2 + 2 * B) * (n ^ (-β) * Q) =
    2 * n ^ (-β) * Q + 2 * B * n ^ (-β) * Q by ring]

theorem gauss_short_span_le {n β Q d B : ℝ} (hn : 1 ≤ n) (hβ' : β ≤ 1 / 4000)
    (hB : 0 < B) (hdB : d ≤ B * n ^ (-(1 / 100 : ℝ)) * Q ^ 2) :
    n ^ (-(20 * β)) * Q ^ 2 + d ≤ (1 + B) * (n ^ (-(20 * β)) * Q ^ 2) := by
  have h : B * n ^ (-(1 / 100 : ℝ)) * Q ^ 2 ≤ B * n ^ (-(20 * β)) * Q ^ 2 := by
    gcongr
    linarith only [hβ']
  linarith only [hdB, h, show (1 + B) * (n ^ (-(20 * β)) * Q ^ 2) =
    n ^ (-(20 * β)) * Q ^ 2 + B * n ^ (-(20 * β)) * Q ^ 2 by ring]

theorem gauss_sqrt_short_span_le {n β Q R B j : ℝ} (hn : 1 ≤ n) (hβ : 0 < β)
    (hQ : 0 < Q) (hB : 0 < B) (_hR : 0 ≤ R) (hj₀ : 1 ≤ j) (hj : j ≤ n ^ β)
    (hR' : R ≤ (1 + B) * (n ^ (-(20 * β)) * Q ^ 2)) :
    Real.sqrt (j * R) ≤ Real.sqrt (1 + B) * (n ^ (-β) * Q) ∧
      j * Real.sqrt R ≤ Real.sqrt (1 + B) * (n ^ (-β) * Q) := by
  have hn₀ := zero_lt_one.trans_le hn
  have hβpow : n ^ (-(20 * β)) = (n ^ (-(10 * β))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn₀.le]
    congr 1
    norm_num
    ring
  have hprod : j * Real.sqrt R ≤ Real.sqrt (1 + B) * (n ^ (-β) * Q) := by
    calc
      _ ≤ n ^ β * Real.sqrt ((1 + B) * (n ^ (-(20 * β)) * Q ^ 2)) := by gcongr
      _ = Real.sqrt (1 + B) * (n ^ (-(9 * β)) * Q) := by
        rw [hβpow, Real.sqrt_mul (by positivity : 0 ≤ 1 + B), ← mul_pow,
          Real.sqrt_sq (by positivity)]
        rw [show -(9 * β) = β + -(10 * β) by ring, Real.rpow_add hn₀]
        ring
      _ ≤ _ := by
        gcongr
        linarith only [hβ]
  refine ⟨?_, hprod⟩
  rw [Real.sqrt_mul (by positivity : 0 ≤ j)]
  have hjS : Real.sqrt j ≤ j := by
    calc
      Real.sqrt j = j ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      _ ≤ j ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hj₀ (by norm_num)
      _ = j := Real.rpow_one _
  exact (mul_le_mul_of_nonneg_right hjS (Real.sqrt_nonneg _)).trans hprod

theorem gauss_initial_noise_le {n β Q j : ℝ} (hn : 1 ≤ n) (hβ : 0 < β)
    (hQ : 0 < Q) (hj : j ≤ n ^ β) :
    j * (n ^ (-(3 * β)) * Q) ≤ n ^ (-β) * Q := by
  calc
    _ ≤ n ^ β * (n ^ (-(3 * β)) * Q) := by gcongr
    _ = n ^ (-(2 * β)) * Q := by
      rw [← mul_assoc, ← Real.rpow_add (zero_lt_one.trans_le hn)]
      congr 2
      ring
    _ ≤ _ := by
      gcongr
      linarith only [hβ]

theorem gauss_join_scale_le {n β c Q : ℝ} (hn : 1 ≤ n) (hβ : β ≤ 1 / 4000)
    (hc : 0 < c) (hQ : c * n ^ (1 / 6 : ℝ) ≤ Q) :
    n ^ (1 / 12 : ℝ) ≤ c⁻¹ * (n ^ (-β) * Q) := by
  have hn₀ := zero_lt_one.trans_le hn
  calc
    _ ≤ n ^ (-(β) + 1 / 6) := Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hβ])
    _ = c⁻¹ * (n ^ (-β) * (c * n ^ (1 / 6 : ℝ))) := by
      rw [Real.rpow_add hn₀]
      field_simp
    _ ≤ _ := by gcongr

/-- A common standard normal couples two centered normal laws with cost controlled by the
square root of their variance difference. -/
theorem gauss_sqrt_diff_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |Real.sqrt s - Real.sqrt t| ≤ Real.sqrt |s - t| := by
  wlog h : t ≤ s generalizing s t
  · rw [abs_sub_comm (Real.sqrt s), abs_sub_comm s]
    exact this ht hs (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt h)),
    abs_of_nonneg (sub_nonneg.mpr h)]
  have he := Real.sq_sqrt hs
  have he' := Real.sq_sqrt ht
  have he'' := Real.sq_sqrt (sub_nonneg.mpr h)
  have hm := Real.sqrt_le_sqrt h
  have hp := mul_nonneg (Real.sqrt_nonneg t) (sub_nonneg.mpr hm)
  nlinarith only [he, he', he'', hp, Real.sqrt_nonneg (s - t),
    sq_nonneg (Real.sqrt s - Real.sqrt t - Real.sqrt (s - t))]

end FPPCurvature
