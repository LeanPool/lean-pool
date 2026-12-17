/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.SpectralBound
public import LeanPool.OrdinaryChowla.PrimeTwist.Expansion

/-!
# Expansion for labelled points and primes

The discrepancy exponent in the normalized edge bound is two thirds.
Both constants are explicit. All dependence on the polynomial height
of the modulus is confined to the threshold on the ambient scale.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ErdosGRH

/-- Constant in the secondary term of the edge estimate. -/
def discrepancyConst : ℝ := 8 * 5121 ^ 2 * 4 * 576000 ^ 2

/-- Constant in the main term of the edge estimate. -/
def arithmeticConst : ℝ := 4 * 18432 * 131072

theorem discrepancyConst_pos : 0 < discrepancyConst := by unfold discrepancyConst; positivity

theorem arithmeticConst_pos : 0 < arithmeticConst := by unfold arithmeticConst; positivity

theorem square_prime_error {n : ℝ} (hn : 0 < n) :
    (576000 * n ^ ((2 : ℝ) / 3)) ^ 2 =
    (576000 : ℝ) ^ 2 * n ^ 2 * n ^ (-(2 : ℝ) / 3) := by
  rw [mul_pow, ← Real.rpow_mul_natCast hn.le, mul_assoc, ← Real.rpow_two n,
    ← Real.rpow_add hn]
  congr 2
  norm_num

/-- Scale and frequency bounds for the chosen grid. -/
theorem grid_control {Y ε : ℝ} (hY : 1 ≤ Y) (hε₀ : Y⁻¹ ≤ ε) (hε₁ : ε ≤ 1) :
    let m := ⌈Y / ε⌉₊
    Y ≤ (m : ℝ) ∧ Y ≤ (m : ℝ) * ε ∧ (m : ℝ) * ε ≤ 2 * Y ∧
      ∀ z ∈ grid m, |time z| ≤ Y ^ 2 := by
  let m := ⌈Y / ε⌉₊
  have hY0 : 0 < Y := by linarith
  have he : 0 < ε := (inv_pos.mpr hY0).trans_le hε₀
  have hlo : Y ≤ (m : ℝ) * ε := (div_le_iff₀ he).mp (Nat.le_ceil _)
  have hhi : (m : ℝ) * ε ≤ 2 * Y := by
    have hceil : (m : ℝ) < Y / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have h := (lt_div_iff₀ he).mp (show (m : ℝ) - 1 < Y / ε by linarith)
    linarith
  have hm : Y ≤ (m : ℝ) := hlo.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hε₁)
  have hm₂ : (m : ℝ) ≤ 2 * Y ^ 2 := by
    have h := (mul_le_mul_of_nonneg_left hε₀ (Nat.cast_nonneg m)).trans hhi
    rw [← div_eq_mul_inv, div_le_iff₀ hY0] at h
    linarith
  refine ⟨hm, hlo, hhi, ?_⟩
  intro z hz
  obtain ⟨hk, hl⟩ := mem_product.mp hz
  have hk' : (z.1 : ℝ) < m := by exact_mod_cast mem_range.mp hk
  have hl' : (z.2 : ℝ) < m := by exact_mod_cast mem_range.mp hl
  rw [time, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128),
    div_le_iff₀ (by norm_num), abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) z.1, Nat.cast_nonneg (α := ℝ) z.2]

variable {ι κ : Type*} {S : Finset ι} {T : Finset κ} {P : Finset ℕ}
  {x : ι → ℝ} {y : κ → ℝ} {Y Q ε M : ℝ} {m : ℕ}

theorem mixing_of_prime_bound {b : ℕ} [NeZero b] (d : ℕ)
    (a : ι → ZMod b) {c : κ → ZMod b} (hc : ∀ j ∈ T, IsUnit (c j))
    (hQ : 0 < Q) (hY : 0 < Y) (hm : Y ≤ (m : ℝ))
    (hm₁ : Y ≤ (m : ℝ) * ε) (hm₂ : (m : ℝ) * ε ≤ 2 * Y)
    (hS : Configuration S x Y M) (hT : Configuration T y Y M)
    (hP : ∀ p ∈ P, Q ≤ (p : ℝ)) (hN : 0 < (P.card : ℝ))
    (h : PrimeBound b m P (576000 * (P.card : ℝ) ^ ((2 : ℝ) / 3))) :
    ((incidences S T P x y a c d Q ε).card : ℝ) / (P.card : ℝ) ^ 2 ≤
      discrepancyConst * M * (P.card : ℝ) ^ (-(2 : ℝ) / 3) *
        Real.sqrt ((S.card : ℝ) * T.card) +
      arithmeticConst * ((rootCount b d : ℝ) / b.totient) *
        (ε * S.card * T.card / Y) := by
  have hφ : 0 < (b.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos b)
  have hm₀ : 0 < (m : ℝ) := hY.trans_le hm
  have hs := spectrum_bound hY hm hS hT a c d h
  have hi := incidence_le_spectrum d a hc hQ hY hm₂ hS hT hP
  rw [div_le_iff₀ (by positivity), ← mul_le_mul_iff_of_pos_right
    (show 0 < (b.totient : ℝ) * (m : ℝ) ^ 2 by positivity)]
  refine hi.trans ((mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 4)).trans ?_)
  rw [square_prime_error hN, mul_add (4 : ℝ), add_mul _ _ ((P.card : ℝ) ^ 2),
    add_mul _ _ ((b.totient : ℝ) * (m : ℝ) ^ 2)]
  refine add_le_add ?_ ?_
  · unfold discrepancyConst
    exact le_of_eq (by ring)
  · let A := arithmeticConst * (rootCount b d : ℝ) * (P.card : ℝ) ^ 2 *
      S.card * T.card * m
    have hA : 0 ≤ A := by unfold A; have := arithmeticConst_pos; positivity
    calc
      _ = A * Y / Y := by rw [mul_div_cancel_right₀ _ hY.ne']; unfold A arithmeticConst; ring
      _ ≤ A * ((m : ℝ) * ε) / Y :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm₁ hA) hY.le
      _ = _ := by unfold A; field_simp

/-- The normalized edge bound. Only the second label family needs to
be explicitly unit-valued, since matching forces it for the first. -/
theorem eventually_mixing (hGRH : GRH.DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q ε M : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y → Y⁻¹ ≤ ε → ε ≤ 1 →
      ∀ (b : ℕ) [NeZero b], (b : ℝ) ≤ Y ^ C → ∀ (d : ℕ)
        {ι κ : Type*} (S : Finset ι) (T : Finset κ) (x : ι → ℝ) (y : κ → ℝ) (a : ι → ZMod b)
        (c : κ → ZMod b), Configuration S x Y M → Configuration T y Y M →
      (∀ j ∈ T, IsUnit (c j)) →
      ((incidences S T (dyadicPrimes Q) x y a c d Q ε).card : ℝ) /
        ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      discrepancyConst * M * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) *
        Real.sqrt ((S.card : ℝ) * T.card) +
      arithmeticConst * ((rootCount b d : ℝ) / b.totient) * (ε * S.card * T.card / Y) := by
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp (eventually_dyadic_lower hGRH)
  filter_upwards [eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop Q₀),
    eventually_norm_twisted_prime_expansion hGRH (max C 2) (le_max_of_le_left hC)]
    with Y hY hYlog hY₀ hprime
  intro Q ε M hQmin hQmax hε₀ hε₁ b _ hb d ι κ S T x y a c hS hT hc
  have hQlog : Real.log Y ≤ Q := by
    refine le_trans ?_ hQmin
    simpa using pow_le_pow_right₀ (show 1 ≤ Real.log Y by linarith) (show 1 ≤ 44 by decide)
  have hQ : 2 ≤ Q := hYlog.trans hQlog
  have hN : 0 < ((dyadicPrimes Q).card : ℝ) := by
    have hp : 0 < Q / Real.log Q := div_pos (by linarith) (Real.log_pos (by linarith))
    linarith [hQ₀ Q (hY₀.trans hQlog)]
  obtain ⟨hm, hm₁, hm₂, htime⟩ := grid_control (by linarith : 1 ≤ Y) hε₀ hε₁
  refine mixing_of_prime_bound d a hc (by linarith) (by linarith) hm hm₁ hm₂ hS hT
    (fun p hp => (mem_dyadicPrimes.mp hp).1) hN ?_
  intro χ z hz
  have hb' : (b : ℝ) ≤ Y ^ (max C 2) :=
    hb.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _))
  have hu : |time z| ≤ Y ^ (max C 2) := by
    refine (htime z hz).trans ?_
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _)
  exact hprime Q hQmin hQmax b hb' χ (time z) hu

end Chowla.PrimeTwist.Spectrum
