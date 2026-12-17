/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.PrimeSum
public import LeanPool.OrdinaryChowla.PrimeTwist.PrimeCount

/-!
# Prime sums for the expansion argument

Uniformity holds for all polynomially bounded moduli and frequencies.
Only the prime-sum input to expansion is treated here. Its lower cutoff
on the prime scale is a 44th power of the logarithm.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist
open ErdosGRH

/-- Transfer the square-root error to a power of the actual prime count. -/
theorem error_le_card_rpow {Q L n : ℝ} (hQ : 2 ≤ Q) (hn : 0 ≤ n)
    (hnQ : Q / Real.log Q ≤ 8 * n) (hlog : Real.log Q ≤ L) (hL : L ^ 22 ≤ Q) :
    Real.sqrt Q * L ^ 3 ≤ 4 * n ^ ((2 : ℝ) / 3) := by
  have hQ0 : 0 < Q := by linarith
  have hlog0 : 0 < Real.log Q := Real.log_pos (by linarith)
  have hL0 : 0 < L := hlog0.trans_le hlog
  have hs : L ^ 11 ≤ Real.sqrt Q := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact hL)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ (0 : ℕ))).mp
  calc
    _ ≤ (Q / Real.log Q) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      calc
        _ ≤ (Real.sqrt Q * L ^ 3) ^ 3 * L ^ 2 := by gcongr
        _ = (Real.sqrt Q) ^ 3 * L ^ 11 := by ring
        _ ≤ (Real.sqrt Q) ^ 3 * Real.sqrt Q := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = Q ^ 2 := by
          rw [show (Real.sqrt Q) ^ 3 * Real.sqrt Q = ((Real.sqrt Q) ^ 2) ^ 2 by ring,
            Real.sq_sqrt hQ0.le]
    _ ≤ (8 * n) ^ 2 := by gcongr
    _ = (4 * n ^ ((2 : ℝ) / 3)) ^ 3 := by
      rw [mul_pow 4, ← Real.rpow_mul_natCast hn,
        show (2 : ℝ) / 3 * (3 : ℕ) = 2 by norm_num, Real.rpow_two]
      ring

/-- A single exponent works for any fixed polynomial height once the main scale is large. -/
theorem conductorLog_pow_le {N : ℕ} [NeZero N] {u Q Y C : ℝ} (hY : 2 ≤ Y) (hC : 0 ≤ C)
    (hYlog : 2 * C + 7 ≤ Real.log Y) (hQ : 2 ≤ Q)
    (hQmin : Real.log Y ^ 44 ≤ Q) (hQmax : Q ≤ Y)
    (hN : (N : ℝ) ≤ Y ^ C) (hu : |u| ≤ Y ^ C) :
    (conductorLog N u (2 * Q)) ^ 22 ≤ Q := by
  have hY0 : 0 < Y := by linarith
  have hQ0 : 0 < Q := by linarith
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hlog0 : 0 < Real.log Y := by linarith
  have hYY : 1 ≤ Y ^ C := Real.one_le_rpow (by linarith) hC
  have h6 : 40 ≤ Y ^ 6 := by
    have : (2 : ℝ) ^ 6 ≤ Y ^ 6 := by gcongr
    linarith
  have hb : 4 * (N : ℝ) * (1 + |u|) * (2 * Q + 6) ≤ Y ^ (2 * C + 7) := by
    calc
      _ ≤ 4 * Y ^ C * (2 * Y ^ C) * (5 * Y) := by
        have h₁ : 1 + |u| ≤ 2 * Y ^ C := by linarith
        have h₂ : 2 * Q + 6 ≤ 5 * Y := by linarith
        gcongr
      _ = 40 * (Y ^ C * Y ^ C * Y) := by ring
      _ ≤ Y ^ 6 * (Y ^ C * Y ^ C * Y) := mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = _ := by
        rw [show 2 * C + 7 = (↑(6 : ℕ) : ℝ) + (C + C + 1) by push_cast; ring,
          Real.rpow_add hY0, Real.rpow_natCast, Real.rpow_add hY0,
          Real.rpow_add hY0, Real.rpow_one]
  have hL : conductorLog N u (2 * Q) ≤ Real.log Y ^ 2 := by
    refine (Real.log_le_log (by positivity) hb).trans ?_
    rw [Real.log_rpow hY0, sq]
    exact mul_le_mul_of_nonneg_right hYlog hlog0.le
  have hL0 : 0 ≤ conductorLog N u (2 * Q) := by
    linarith [two_le_conductorLog (N := N) u (X := 2 * Q) (by linarith)]
  calc
    _ ≤ (Real.log Y ^ 2) ^ 22 := by gcongr
    _ ≤ Q := by rw [← pow_mul]; exact hQmin

/-- The uniform estimate in the expansion lemma with the error expressed as
the two-thirds power of the number of primes. -/
theorem eventually_norm_twisted_prime_expansion (hGRH : GRH.DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y →
      ∀ (N : ℕ) [NeZero N], (N : ℝ) ≤ Y ^ C →
      ∀ (χ : DirichletCharacter ℂ N) (u : ℝ), |u| ≤ Y ^ C →
      ‖∑ p ∈ dyadicPrimes Q, χ p * (p : ℂ) ^ ((u : ℂ) * I)‖ ≤
        (if χ = 1 then 96 * ((dyadicPrimes Q).card : ℝ) / (1 + |u|) else 0) +
        576000 * ((dyadicPrimes Q).card : ℝ) ^ ((2 : ℝ) / 3) := by
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.1 (eventually_dyadic_lower hGRH)
  filter_upwards [eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 * C + 7)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop Q₀)] with Y hY hYlog hY₀
  intro Q hQmin hQmax N _ hN χ u hu
  have hQlog : Real.log Y ≤ Q := by
    refine le_trans ?_ hQmin
    simpa using pow_le_pow_right₀ (show 1 ≤ Real.log Y by linarith) (show 1 ≤ 44 by decide)
  have hQ : 2 ≤ Q := by linarith
  have hQ0 : 0 < Q := by linarith
  have hcard := hQ₀ Q (hY₀.trans hQlog)
  have hlog : Real.log Q ≤ conductorLog N u (2 * Q) := by
    have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
    have hNu : 4 ≤ 4 * (N : ℝ) * (1 + |u|) := by nlinarith [abs_nonneg u]
    exact Real.log_le_log hQ0 (by nlinarith)
  have hpow := conductorLog_pow_le hY hC hYlog hQ hQmin hQmax hN hu
  have herr := error_le_card_rpow hQ (by positivity) hcard hlog hpow
  refine (norm_twisted_prime_dyadic hGRH χ u hQ).trans (add_le_add ?_ ?_)
  · split_ifs with hχ
    · rw [← div_div, mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · exact le_rfl
  · rw [mul_assoc]
    linarith

end Chowla.PrimeTwist
