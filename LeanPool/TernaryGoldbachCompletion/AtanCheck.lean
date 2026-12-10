/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.BoxFunctions
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # AtanCheck

Part of the certified ternary Goldbach development. -/

@[expose] public section

open Real
namespace GoldbachEnergy

/-- A rational lower bound for pi with denominator `10 ^ 20`. -/
def piLower : ℚ := 314159265358979323846 / 10 ^ 20
/-- A rational upper bound for pi with denominator `10 ^ 20`. -/
def piUpper : ℚ := 314159265358979323847 / 10 ^ 20

theorem pi_endpoint_bounds : (piLower : ℝ) ≤ π ∧ π ≤ (piUpper : ℝ) := by
  rw [show (piLower : ℝ) = 3.14159265358979323846 by norm_num [piLower],
      show (piUpper : ℝ) = 3.14159265358979323847 by norm_num [piUpper]]
  exact ⟨Real.pi_gt_d20.le, Real.pi_lt_d20.le⟩

/-- Rational Taylor bounds for arctangent at a small argument. -/
def smallAtan (t : ℚ) : RatBounds :=
  let l := t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9 - t ^ 11 / 11
  ⟨l, l + t ^ 13 / 13⟩

theorem smallAtan_sound (t : ℚ) (ht : 0 ≤ t) : (smallAtan t).Contains (Real.arctan t) := by
  simpa [smallAtan, atanLower, RatBounds.Contains] using
    (arctan_enclosure (by exact_mod_cast ht : 0 ≤ (t : ℝ)))

/-- Enclose pi divided by `d` minus a value in the interval `s`. -/
def piPartMinus (d : ℚ) (s : RatBounds) : RatBounds := ⟨piLower / d - s.hi, piUpper / d - s.lo⟩

theorem piPartMinus_sound (d : ℚ) (hd : 0 < d) {s : RatBounds} {x : ℝ} (h : s.Contains x) :
    (piPartMinus d s).Contains (π / d - x) := by
  have hd' : 0 ≤ (d : ℝ) := by exact_mod_cast hd.le
  simpa [RatBounds.Contains, piPartMinus] using And.intro
    (sub_le_sub (div_le_div_of_nonneg_right pi_endpoint_bounds.1 hd') h.2)
    (sub_le_sub (div_le_div_of_nonneg_right pi_endpoint_bounds.2 hd') h.1)

/-- Rational arctangent bounds on the unit interval. -/
def atanUnit (t : ℚ) : RatBounds :=
  if t ≤ 1 / 2 then smallAtan t else piPartMinus 4 (smallAtan ((1 - t) / (1 + t)))

theorem atanUnit_sound (t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (atanUnit t).Contains (Real.arctan t)
  := by
  unfold atanUnit; split
  · exact smallAtan_sound _ h0
  · rw [atan_shift (by exact_mod_cast h0 : 0 ≤ (t : ℝ))]
    have h := piPartMinus_sound 4 (by norm_num)
      (smallAtan_sound ((1 - t) / (1 + t)) (div_nonneg (sub_nonneg.mpr h1) (by positivity)))
    simpa using h

/-- Rational bounds for a nonnegative arctangent using reciprocal reduction above one. -/
def atanPos (t : ℚ) := if t ≤ 1 then atanUnit t else piPartMinus 2 (atanUnit t⁻¹)

theorem atanPos_sound (t : ℚ) (ht : 0 ≤ t) : (atanPos t).Contains (Real.arctan t) := by
  unfold atanPos; split
  · exact atanUnit_sound _ ht (by assumption)
  · rename_i hh
    have hr := lt_of_not_ge hh
    have h0 : 0 < t := by linarith
    have h := piPartMinus_sound 2 (by norm_num) (atanUnit_sound t⁻¹ (inv_nonneg.mpr ht)
      (inv_le_one_of_one_le₀ hr.le))
    have he := Real.arctan_inv_of_pos (by exact_mod_cast h0 : 0 < (t : ℝ))
    simpa [he] using h

end GoldbachEnergy
