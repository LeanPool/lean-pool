/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.RawBounds
public import LeanPool.OrdinaryChowla.Lift.Height

/-!
# Polynomial height and lift precision

The constants in the physical coefficient bound depend only on
horizontal dimension and degree. The multiplier after all central
rounds exceeds the actual rational separation threshold.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {r N b a l : ℕ} {D K R Y U H : ℝ}

/-- Common exponent for physical coefficients, denominator bounds and
the Taylor approximation input. -/
def physicalPower (N b : ℕ) := 3 * b + 14 * N + 3

/-- Constant for converting bounds on the chart to bounds on the physical interval. -/
def physicalConst (r N : ℕ) :=
  windowCost N ^ 2 * (1 + 128 * (r : ℝ) ^ 2) * (((N : ℝ) + 1) * (N + 2 : ℝ)) ^ N

theorem physicalConst_pos (r N : ℕ) : 0 < physicalConst r N := by
  unfold physicalConst
  have := windowCost_pos N
  positivity

theorem physicalPower_base (N b : ℕ) : b ≤ physicalPower N b := by
  unfold physicalPower; omega

theorem physicalPower_exp (N b : ℕ) : exponent N ≤ physicalPower N b := by
  unfold physicalPower exponent; omega

theorem physicalPower_two (N b : ℕ) : 2 ≤ physicalPower N b := by
  unfold physicalPower; omega

theorem windowError_bound (r : ℕ) (hR : 1 ≤ R)
    (_hD₀ : 0 ≤ D) (hD : D ≤ R) (hK₀ : 0 ≤ K) (hK : K ≤ R) :
    windowError r D K R ≤ (1 + 128 * (r : ℝ) ^ 2) * R ^ 3 := by
  have hr := zero_lt_one.trans_le hR
  have hk : K ≤ R ^ 3 := hK.trans
    (by simpa using pow_le_pow_right₀ hR (show 1 ≤ 3 by decide))
  calc
    _ ≤ R ^ 3 + 2 * (r : ℝ) ^ 2 * R * (4 * R + 4 * R) ^ 2 := by
      rw [windowError]
      gcongr
    _ = _ := by ring

theorem physicalError_height (hY : 1 ≤ Y) (hc : physicalConst r N ≤ Y)
    (hD₀ : 0 ≤ D) (hD : D ≤ Y ^ b) (hK₀ : 0 ≤ K) (hK : K ≤ Y ^ b) :
    physicalError r N D K (Y ^ b) Y ≤ Y ^ physicalPower N b := by
  have hy := zero_lt_one.trans_le hY
  have hw := windowCost_pos N
  have hr : 1 ≤ Y ^ b := one_le_pow₀ hY
  have hv := windowError_bound r hr hD₀ hD hK₀ hK
  have hv₀ : 0 ≤ windowError r D K (Y ^ b) := by unfold windowError; positivity
  have hz : (N : ℝ) + 2 * Y ^ 2 ≤ ((N : ℝ) + 2) * Y ^ 2 := by
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hY)) le_rfl
  calc
    _ ≤ windowCost N * (windowCost N * ((1 + 128 * (r : ℝ) ^ 2) * (Y ^ b) ^ 3) *
        (((N : ℝ) + 1) * (((N : ℝ) + 2) * Y ^ 2)) ^ N) := by
      unfold physicalError remoteCost
      gcongr
    _ = physicalConst r N * Y ^ (3 * b + 2 * N) := by
      unfold physicalConst
      rw [pow_add, pow_mul, pow_mul, ← mul_assoc ((N : ℝ) + 1), mul_pow]
      ring
    _ ≤ Y * Y ^ (3 * b + 2 * N) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hY (by unfold physicalPower; omega)

theorem clearance_bound (hL : (l : ℝ) ≤ R) (hR : 1 ≤ R)
    (hU₀ : 0 ≤ U) (hU : U ≤ R) (hB : loopBound l U ≤ R)
    (hH₀ : 0 ≤ H) (hH : H ≤ R) : clearance l U H ≤ 7 * R ^ 6 := by
  have hR₀ := zero_lt_one.trans_le hR
  have hB₀ : 0 ≤ loopBound l U := by unfold loopBound; positivity
  have hH₄ := hH.trans (show R ≤ R ^ 4 by simpa using pow_le_pow_right₀ hR (show 1 ≤ 4 by decide))
  have hH₆ := hH.trans (show R ≤ R ^ 6 by simpa using pow_le_pow_right₀ hR (show 1 ≤ 6 by decide))
  have hres : residueBound l U H ≤ 2 * R * R * R := by
    unfold residueBound
    gcongr
  have hh : 0 ≤ residueBound l U H := by unfold residueBound; positivity
  calc
    _ ≤ R ^ 2 * (R ^ 4 + 2 * R * (2 * R * R * R)) + 2 * R ^ 6 := by
      unfold clearance
      exact add_le_add (mul_le_mul (pow_le_pow_left₀ hB₀ hB 2)
        (add_le_add hH₄ (mul_le_mul (mul_le_mul_of_nonneg_left hU (by norm_num))
          hres hh (by positivity))) (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_left hH₆ (by norm_num))
    _ = _ := by ring

theorem scale_length_le {Q : ℝ} {n : ℕ} (h : Scale Y Q n) (ha : 2 ≤ a) :
    (length Y n : ℝ) ≤ Y ^ a := by
  have hh : (length Y n : ℝ) ≤ 5 * Y :=
    h.len.trans (mul_le_mul_of_nonneg_left (h.log_q.trans h.upper) (by norm_num))
  exact (hh.trans (by nlinarith [h.y16] : 5 * Y ≤ Y ^ 2)).trans
    (pow_le_pow_right₀ (by linarith [h.y16]) ha)

theorem scale_precision {Q : ℝ} {n M : ℕ} (h : Scale Y Q n) (hN : exponent N ≤ a)
    (ha : 2 ≤ a) (hlog : 16 * (exponent a : ℝ) ≤ Real.log Y)
    (hm : Q ^ rounds Y ≤ (M : ℝ)) (hH₀ : 0 ≤ H) (hH : H ≤ Y ^ a) :
    clearance (length Y n) ((2 * Q) ^ N) H < M := by
  have hY : 1 ≤ Y := by linarith [h.y16]
  have hp := pow_le_pow_right₀ hY hN
  have hQ := h.qpos
  have hY₀ := h.ypos
  refine (clearance_bound (scale_length_le h ha) (one_le_pow₀ hY)
    (by positivity) ((h.prime_power N).trans hp) ((h.power_bound N).trans hp)
    hH₀ hH).trans_lt ?_
  calc
    _ < Y * (Y ^ a) ^ 6 := mul_lt_mul_of_pos_right (by linarith [h.y16]) (by positivity)
    _ ≤ Y ^ (4 * exponent a + 2) := by
      rw [← pow_mul, ← pow_succ']
      exact pow_le_pow_right₀ hY (by unfold exponent; omega)
    _ ≤ _ := h.multiplier hlog hm

end Chowla.PrimeTwist.Spectrum
