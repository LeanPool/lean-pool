/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.StripPhases

/-!
# Counting incidences with a thin strip

The estimate applies directly to a strip with arbitrary real vertex
marks. Simultaneous approximation gives as many translated frequencies
as needed at polynomial cost. The prime-sum error is independent of that
number.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α ι κ : Type*} [Fintype α] {B J : ℕ} {x b : ι → ℝ} {y c : κ → ℝ}
  {S : Finset ι} {T : Finset κ} {E : Finset ((ι × ℕ) × (κ × ℕ))}
  {W ℓ : α → ℝ} {a R K H Y Z Q M τ C : ℝ}

/-- The direct strip estimate. Only a polynomial-size frequency window
is needed, and the main term gains a factor of the requested cardinality. -/
theorem PrimeQuality.strip_count (hp : PrimeQuality Y Q Z)
    (hS : Configuration S x Y M) (hT : Configuration T y Y M)
    (hK : 1 ≤ K) (hB : 32 * ((Fintype.card α : ℝ) + 1) * K ≤ B) (hJ : 0 < J)
    (hR : (B : ℝ) ^ Fintype.card α * J ≤ R)
    (hτ : R * τ ≤ 1 / 32) (hn : StripNormal a ℓ)
    (hg : HorizontalGap W R) (hW : ∀ t, |W t| ≤ H)
    (hZ : Y + 16 * Y * (R + Fintype.card α * ((R + 1) * H)) ≤ Z)
    (hsub : E ⊆ (S ×ˢ dyadicPrimes Q) ×ˢ (T ×ˢ dyadicPrimes Q))
    (hd : ∀ e ∈ E, |displacement Y x y e| ≤ 32)
    (he : ∀ e ∈ E, InStrip a ℓ W K τ (b e.1.1 - c e.2.1) (displacement Y x y e)) :
    (E.card : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      detectionError * M * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) *
        Real.sqrt ((S.card : ℝ) * T.card) +
      detectionMain * ((S.card : ℝ) * T.card) / (Y * (J : ℝ)) := by
  have hB₁ : 3 * ((Fintype.card α : ℝ) + 1) ≤ B :=
    (show 3 * ((Fintype.card α : ℝ) + 1) ≤ 32 * ((Fintype.card α : ℝ) + 1) by
      linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)]).trans
      ((le_mul_of_one_le_right (by positivity) hK).trans hB)
  have hB₀ : 0 < B := by
    have hh : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hB₁
    exact_mod_cast hh
  obtain ⟨L, h, k, hL, A₀⟩ := exists_approximations ℓ hB₀ hJ
  have A : Approximations L h k ℓ B R :=
    ⟨A₀.sep, fun i hi => (A₀.height i hi).trans hR, A₀.close⟩
  have hF := A.control hB₁ hn hg hW hp.one_le_Y hZ
  have hY := hp.Y_pos
  have hm : (⌈Y⌉₊ : ℝ) * 32 ≤ 64 * Y :=
    by linarith [Nat.ceil_lt_add_one hY.le, hp.one_le_Y]
  have hE : Detected E S T (dyadicPrimes Q) ⌈Y⌉₊ L (-(0 / Y)) x y
      (stripTime Y a W h k) (stripMark h b) (stripMark h c) := by
    refine ⟨hsub, fun e h => log_near_of_displacement hY hm (by simpa using hd e h), ?_⟩
    intro e hedge i hi
    rw [stripMark_phase]
    exact A.phase hK hB hτ hi (he e hedge)
  refine (hp.detect (Nat.le_ceil Y) hS hT (card_pos.mp (hJ.trans_le hL)) hF
    (by simp [stripMark]) (by simp [stripMark]) hE).trans (add_le_add le_rfl ?_)
  exact div_le_div_of_nonneg_left (mul_nonneg detectionMain_pos.le (by positivity))
    (by positivity) (mul_le_mul (Nat.le_ceil Y) (Nat.cast_le.mpr hL)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem strip_frequency_window (r : ℕ) (hY : 64 ≤ Y) (hr : (r : ℝ) ≤ Y)
    (hR : 0 ≤ R) (hRY : R ≤ Y) (hC : 0 ≤ C) :
    Y + 16 * Y * (R + r * ((R + 1) * Y ^ C)) ≤ Y ^ (C + 4) := by
  have hY₁ : 1 ≤ Y := by linarith
  have hY₀ : 0 < Y := by linarith
  have hH : 1 ≤ Y ^ C := Real.one_le_rpow hY₁ hC
  have hA : R + r * ((R + 1) * Y ^ C) ≤ 3 * Y ^ 2 * Y ^ C := by
    calc
      _ ≤ Y + Y * ((Y + 1) * Y ^ C) := by gcongr
      _ ≤ Y * (Y * Y ^ C) + Y * ((2 * Y) * Y ^ C) := by
        exact add_le_add (le_mul_of_one_le_right hY₀.le (one_le_mul_of_one_le_of_one_le hY₁ hH))
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hY₀.le)
      _ = _ := by ring
  rw [Real.rpow_add hY₀, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc
    _ ≤ Y ^ 3 * Y ^ C + 16 * Y * (3 * Y ^ 2 * Y ^ C) := by
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left hA (by positivity))
      exact (show Y ≤ Y ^ 3 by simpa using pow_le_pow_right₀ hY₁ (show 1 ≤ 3 by decide)).trans
        (le_mul_of_one_le_right (by positivity) hH)
    _ = 49 * (Y ^ 3 * Y ^ C) := by ring
    _ ≤ Y * (Y ^ 3 * Y ^ C) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end Chowla.PrimeTwist.Spectrum
