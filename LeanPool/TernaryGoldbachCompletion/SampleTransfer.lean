/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.LookupSamples
public import LeanPool.TernaryGoldbachCompletion.LookupOperation

/-! # SampleTransfer

Part of the certified ternary Goldbach development. -/

@[expose] public section

open RadixExp GoldbachEnergy
namespace ExpLookup

/-- Read the positive-argument enclosure represented by a checked sample. -/
def Sample.positive (s : Sample) : RatBounds := asBounds ⟨s.lo, s.hi⟩
/-- Use the sample enclosure directly or invert its endpoints according to the argument sign. -/
def Sample.atSign (s : Sample) (x : ℚ) : RatBounds :=
  let b := s.positive
  if 0 ≤ x then b else ⟨b.hi⁻¹, b.lo⁻¹⟩

theorem sample_sound (s : Sample) (hs : s.check = true) (x : ℚ)
    (hl : (s.n : ℚ) / ticks ≤ |x|) (hh : |x| ≤ ((s.n + 1 : Nat) : ℚ) / ticks) :
    (s.atSign x).Contains (Real.exp (x : ℝ)) := by
  obtain ⟨hn, hp, hL, hH⟩ := of_decide_eq_true hs
  have p : (0 : ℝ) < (s.positive.lo : ℝ) := by
    simp only [Sample.positive, asBounds, Rat.cast_div, Rat.cast_natCast]
    exact div_pos (by exact_mod_cast hp) (by norm_num [arithmeticScale])
  have lx : (s.n : ℝ) / ticks ≤ |(x : ℝ)| := by
    have h : (↑((s.n : ℚ) / ticks) : ℝ) ≤ ((|x| : ℚ) : ℝ) := Rat.cast_le.mpr hl
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_abs] using h
  have hx : |(x : ℝ)| ≤ ((s.n + 1 : Nat) : ℝ) / ticks := by
    have h : ((|x| : ℚ) : ℝ) ≤ (↑(((s.n + 1 : Nat) : ℚ) / ticks) : ℝ) := Rat.cast_le.mpr hh
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_abs] using h
  have L := (at_ticks s.n (by omega)).1.trans (Real.exp_le_exp.mpr lx)
  have H := (Real.exp_le_exp.mpr hx).trans (at_ticks (s.n + 1) hn).2
  have b : s.positive.Contains (Real.exp |(x : ℝ)|) := by
    simp only [asBounds, Rat.cast_div, Rat.cast_natCast] at L H
    simp only [Sample.positive, asBounds, RatBounds.Contains, Rat.cast_div, Rat.cast_natCast]
    refine ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hL) (by positivity)).trans L,
      H.trans (div_le_div_of_nonneg_right (by exact_mod_cast hH) (by positivity))⟩
  by_cases pos : 0 ≤ x
  · simpa [Sample.atSign, pos, abs_of_nonneg (by exact_mod_cast pos : (0 : ℝ) ≤ x)] using b
  · have neg : (x : ℝ) < 0 := by exact_mod_cast lt_of_not_ge pos
    simpa [Sample.atSign, pos, abs_of_neg neg, RatBounds.Contains] using exp_neg_bounds p b

end ExpLookup
