/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith

/-! Summation of the shortfall bounds over two integer indices. -/

public section

namespace FPPLattice

open MeasureTheory Set
open scoped ENNReal

private theorem sc_tight_summable {b : ℝ} (hb : 0 < b) :
    Summable fun i : ℤ => Real.exp (-(b * (1 + |(i : ℝ)|) ^ (1 / 4 : ℝ))) := by
  have hn : Summable fun n : ℕ => Real.exp (-(b * (1 + (n : ℝ)) ^ (1 / 4 : ℝ))) := by
    have hs := (Real.summable_one_div_nat_add_rpow 1 2).2 (by norm_num)
    have hmajor := hs.mul_left ((Nat.factorial 8 : ℝ) / b ^ 8)
    apply hmajor.of_nonneg_of_le (fun n => (Real.exp_pos _).le)
    intro n
    let a : ℝ := 1 + n
    have ha : 0 < a := by dsimp [a]; positivity
    have hp : (a ^ (1 / 4 : ℝ)) ^ (8 : ℕ) = a ^ (2 : ℝ) := by
      rw [← Real.rpow_mul_natCast ha.le]
      norm_num
    have hf : 0 < (Nat.factorial 8 : ℝ) := by exact_mod_cast Nat.factorial_pos 8
    let x := b * a ^ (1 / 4 : ℝ)
    have hx : 0 < x := by dsimp [x]; positivity
    have h := Real.pow_div_factorial_le_exp x hx.le 8
    change Real.exp (-x) ≤ ((Nat.factorial 8 : ℝ) / b ^ 8) * (1 / |(n : ℝ) + 1| ^ (2 : ℝ))
    rw [show |(n : ℝ) + 1| = a by rw [abs_of_nonneg (by positivity)]; dsimp [a]; ring]
    rw [Real.exp_neg]
    calc
      _ ≤ (x ^ (8 : ℕ) / (Nat.factorial 8 : ℝ))⁻¹ := inv_anti₀ (by positivity) h
      _ = _ := by dsimp only [x]; rw [mul_pow, hp]; field_simp
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
  · simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hn
  · simpa only [Int.cast_neg, abs_neg, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hn

theorem sc_tight_exists_sum_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {K b : ℝ} (hK : 0 < K) (hb : 0 < b) :
    ∃ B : ℝ, 0 < B ∧ ∀ (l : ℝ), 0 ≤ l → ∀ E : ℤ → ℤ → Set Ω,
      (∀ i j, P (E i j) ≤ ENNReal.ofReal
        (K * Real.exp (-(b * (1 + l + |(i : ℝ)| + |(j : ℝ)|) ^ (1 / 4 : ℝ))))) →
      P (⋃ i, ⋃ j, E i j) ≤ ENNReal.ofReal (B * Real.exp (-(b / 3 * (1 + l) ^ (1 / 4 : ℝ)))) := by
  let g (i : ℤ) := Real.exp (-(b / 3 * (1 + |(i : ℝ)|) ^ (1 / 4 : ℝ)))
  let S := ∑' i : ℤ, g i
  have hg (i : ℤ) : 0 < g i := Real.exp_pos _
  have hs := sc_tight_summable (show 0 < b / 3 by positivity)
  have hS : 0 < S := (hg 0).trans_le (hs.le_tsum 0 fun i _ => (hg i).le)
  refine ⟨K * S * S, by positivity, fun l hl E hE => ?_⟩
  let q := Real.exp (-(b / 3 * (1 + l) ^ (1 / 4 : ℝ)))
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hsplit (i j : ℤ) : Real.exp (-(b * (1 + l + |(i : ℝ)| + |(j : ℝ)|) ^ (1 / 4 : ℝ))) ≤
      q * g i * g j := by
    let d := 1 + l + |(i : ℝ)| + |(j : ℝ)|
    have hp {a : ℝ} (ha : 0 ≤ a) (had : a ≤ d) := Real.rpow_le_rpow ha had
      (show 0 ≤ (1 / 4 : ℝ) by norm_num)
    have h₀ := hp (a := 1 + l) (by positivity) (by
      dsimp [d]
      linarith only [abs_nonneg (i : ℝ), abs_nonneg (j : ℝ)])
    have h₁ := hp (a := 1 + |(i : ℝ)|) (by positivity)
      (by dsimp [d]; linarith only [hl, abs_nonneg (j : ℝ)])
    have h₂ := hp (a := 1 + |(j : ℝ)|) (by positivity)
      (by dsimp [d]; linarith only [hl, abs_nonneg (i : ℝ)])
    dsimp only [q, g]
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change -(b * d ^ (1 / 4 : ℝ)) ≤ _
    have hb' : 0 ≤ b / 3 := by positivity
    linarith only [mul_le_mul_of_nonneg_left h₀ hb', mul_le_mul_of_nonneg_left h₁ hb',
      mul_le_mul_of_nonneg_left h₂ hb', show b = 3 * (b / 3) by ring]
  have hts : ∑' i : ℤ, ENNReal.ofReal (g i) = ENNReal.ofReal S :=
    (ENNReal.ofReal_tsum_of_nonneg (fun i => (hg i).le) hs).symm
  calc
    _ ≤ ∑' i : ℤ, ∑' j : ℤ, P (E i j) :=
      (measure_iUnion_le _).trans (tsum_le_tsum fun i => measure_iUnion_le _)
    _ ≤ ∑' i : ℤ, ∑' j : ℤ, ENNReal.ofReal (K * q) * ENNReal.ofReal (g i) *
        ENNReal.ofReal (g j) := by
      apply tsum_le_tsum
      intro i
      apply tsum_le_tsum
      intro j
      refine (hE i j).trans ?_
      dsimp only
      rw [← ENNReal.ofReal_mul (mul_nonneg hK.le hq), ← ENNReal.ofReal_mul
        (mul_nonneg (mul_nonneg hK.le hq) (hg i).le)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ K * (q * g i * g j) := mul_le_mul_of_nonneg_left (hsplit i j) hK.le
        _ = _ := by ring
    _ = _ := by
      simp only [ENNReal.tsum_mul_left, hts, mul_assoc]
      rw [ENNReal.tsum_mul_right, hts]
      rw [← ENNReal.ofReal_mul hS.le, ← ENNReal.ofReal_mul (mul_nonneg hK.le hq)]
      congr 1
      change K * q * (S * S) = K * (S * (S * q))
      ring

end FPPLattice
