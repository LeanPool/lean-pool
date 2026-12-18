/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Mellin.Factors
public import LeanPool.OrdinaryChowla.PrimeTwist.Expansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Prime polynomial estimate normalized by reciprocal mass -/

@[expose] public noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin
open MarkedArithmetic Levels.Band PrimeTwist Filter

variable {S T : Finset ℕ} {P Q H X U : ℝ}

theorem card_bounds (hT : BandBounds T P Q H) :
    Q / H ≤ (T.card : ℝ) ∧ (mass T)⁻¹ * T.card ≤ 2 * Q := by
  have hq : 0 < Q := by linarith [hT.ppos, hT.ple]
  have h := hT.mass_pos
  constructor
  · calc
      _ ≤ Q * mass T := by rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left hT.mass hq.le
      _ ≤ ∑ _p ∈ T, (1 : ℝ) := by
        rw [mass, mul_sum]
        refine sum_le_sum fun p hp => ?_
        have hp' := (hT.prime p hp).pos
        rw [mul_one_div, div_le_iff₀ (by positivity), one_mul]
        exact (hT.span p hp).1
      _ = _ := by simp
  rw [inv_mul_le_iff₀ h]
  calc
    _ = ∑ _p ∈ T, (1 : ℝ) := by simp
    _ ≤ mass T * (2 * Q) := by
      rw [mass, sum_mul]
      refine sum_le_sum fun p hp => ?_
      have hp' := (hT.prime p hp).pos
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), one_mul]
      exact (hT.span p hp).2.le

theorem card_power_bound (hT : BandBounds T P Q H) (hU : 0 < U)
    (hH : H ≤ U) (hQ : U ^ 7 ≤ Q) :
    (T.card : ℝ) ^ ((2 : ℝ) / 3) ≤ (T.card : ℝ) / U ^ 2 := by
  have h₀ : 0 < H := zero_lt_one.trans_le hT.hpos
  have hc : U ^ 6 ≤ (T.card : ℝ) := by
    refine le_trans ?_ (card_bounds hT).1
    rw [le_div_iff₀ h₀]
    exact (mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ U ^ 6)).trans
      (by rw [← pow_succ]; exact hQ)
  have hc₃ : U ^ 2 ≤ (T.card : ℝ) ^ ((1 : ℝ) / 3) := by
    have he : (U ^ 6) ^ ((1 : ℝ) / 3) = U ^ 2 := by
      rw [← Real.rpow_natCast_mul hU.le]
      norm_num
    exact he.ge.trans (Real.rpow_le_rpow (by positivity) hc (by norm_num))
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hc₃ (by positivity :
    (0 : ℝ) ≤ (T.card : ℝ) ^ ((2 : ℝ) / 3))).trans ?_
  have hc' : (0 : ℝ) < T.card := lt_of_lt_of_le (by positivity) hc
  rw [← Real.rpow_add hc', show (2 : ℝ) / 3 + 1 / 3 = 1 by norm_num, Real.rpow_one]

/-- Normalized prime polynomial estimate uniformly through polynomial heights. -/
theorem prime_bound (hGRH : GRH.DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ X : ℝ in atTop, ∀ {P Q H U : ℝ}, BandBounds (dyadicPrimes Q) P Q H →
      0 < U → H ≤ U → U ^ 7 ≤ Q → Real.log X ^ 44 ≤ Q → Q ≤ X →
      ∀ {q : ℕ} [NeZero q], (q : ℝ) ≤ X ^ C → ∀ (χ : DirichletCharacter ℂ q) (s : ℝ),
        |s| ≤ X ^ C → (mass (dyadicPrimes Q))⁻¹ * ‖primeSum (dyadicPrimes Q) χ s‖ ≤
          10 ^ 7 * Q * (1 / (1 + |s|) + 1 / U ^ 2) := by
  filter_upwards [eventually_norm_twisted_prime_expansion hGRH C hC] with X hX
  intro P Q H U hT hU hH hQ hL hQ' q _ hq χ s hs
  let T := dyadicPrimes Q
  have hm : 0 < mass T := hT.mass_pos
  have hx : 0 < Q := by linarith [hT.ple, hT.ppos]
  have he : primeSum T χ s = ∑ p ∈ T, χ p * (p : ℂ) ^ ((s : ℂ) * Complex.I) := by
    refine sum_congr rfl fun p hp => ?_
    rw [osc_log_nat s (hT.prime p hp).ne_zero]
  have hp : ‖primeSum T χ s‖ ≤
      (T.card : ℝ) * (96 / (1 + |s|) + 576000 / U ^ 2) := by
    rw [he, mul_add]
    refine (hX Q hL hQ' q hq χ s hs).trans (add_le_add ?_ ?_)
    · split
      · exact le_of_eq (by dsimp only [T]; ring)
      positivity
    refine (mul_le_mul_of_nonneg_left (card_power_bound hT hU hH hQ)
      (by norm_num : (0 : ℝ) ≤ 576000)).trans ?_
    exact le_of_eq (by dsimp only [T]; ring)
  refine (mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hm.le)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (card_bounds hT).2 (by positivity :
      (0 : ℝ) ≤ 96 / (1 + |s|) + 576000 / U ^ 2)).trans ?_
  field_simp
  nlinarith [abs_nonneg s, sq_nonneg U]

end Chowla.Mellin
