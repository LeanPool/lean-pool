/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Mellin.Factors
public import LeanPool.OrdinaryChowla.Mellin.Localization
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The finite Mellin transform of the extended marked sequence -/

@[expose] public noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

open MarkedArithmetic Levels.Band

variable {Y Q P H D X : ℝ} {S T : Finset ℕ} {q j : ℕ}

theorem nu_mul (hS : BandBounds S P D H) (hT : BandBounds T P Q H)
    (hd : Disjoint S T) {p : ℕ} (hp : p ∈ T) (j n : ℕ) :
    ν S j (p * n) = ν S j n := by
  unfold ν Levels.Band.count
  congr 1
  refine sum_congr rfl fun v _ => ?_
  have hc : Nat.Coprime (∏ i, (v i : ℕ)) p := by
    refine Nat.Coprime.prod_left fun i _ => ?_
    apply (Nat.coprime_primes (hS.prime _ (v i).property) (hT.prime _ hp)).mpr
    exact fun he => disjoint_left.mp hd (v i).property (he.symm ▸ hp)
  simp only [hc.dvd_mul_left]

theorem coeff_mul (hS : BandBounds S P D H) (hT : BandBounds T P Q H)
    (hd : Disjoint S T) {p : ℕ} (hp : p ∈ T) {n : ℕ} (hn : 0 < n)
    (j : ℕ) (χ : DirichletCharacter ℂ q) (s : ℝ) :
    coeff S j χ s (p * n) = -(χ p * osc s (Real.log p)) * coeff S j χ s n := by
  have hp' := (hT.prime _ hp).pos
  rw [coeff, L_mul_prime (hT.prime p hp), nu_mul hS hT hd hp, Nat.cast_mul, map_mul,
    Nat.cast_mul, Real.log_mul (by positivity) (by positivity), osc_add, coeff,
    Complex.ofReal_neg]
  ring

theorem shortMark_sum (hT : BandBounds T P Q H) (hY : 0 < Y) (f : ℕ → ℂ) :
    (∑ n ∈ block (Q * Y) 8, f n * (shortMark T Y n : ℂ)) =
      ((mass T : ℂ))⁻¹ * ∑ p ∈ T, ∑ k ∈ block Y 4, f (p * k) := by
  have hq : 0 < Q := by linarith [hT.ppos, hT.ple]
  simp only [shortMark, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum,
    apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
  simp_rw [mul_left_comm (f _ : ℂ) ((mass T : ℂ))⁻¹, ← mul_sum]
  congr 1
  simp_rw [mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_filter]
  symm
  have hp' := (hT.prime p hp).pos
  refine sum_bij (fun k _ => p * k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    refine mem_filter.mpr ⟨?_, dvd_mul_right _ _, by rwa [Nat.mul_div_cancel_left k hp']⟩
    obtain ⟨hl, hu⟩ := hT.span p hp
    obtain ⟨h1, h2⟩ := (mem_block (by positivity)).mp hk
    rw [mem_block (by positivity), Nat.cast_mul]
    exact ⟨by linarith [mul_le_mul hl h1 (by positivity) (by positivity)],
      by linarith [mul_le_mul hu.le h2 (by positivity) (by positivity)]⟩
  · intro i _ k _ he
    exact Nat.eq_of_mul_eq_mul_left hp' he
  intro n hn
  obtain ⟨_, hd, hk⟩ := mem_filter.mp hn
  exact ⟨n / p, hk, Nat.mul_div_cancel' hd⟩

theorem shortMark_factor (hS : BandBounds S P D H) (hT : BandBounds T P Q H)
    (hd : Disjoint S T) (hY : 0 < Y)
    (j : ℕ) (χ : DirichletCharacter ℂ q) (s : ℝ) :
    (∑ n ∈ block (Q * Y) 8, extended S T Y j χ s n) =
      -((mass T : ℂ))⁻¹ * primeSum T χ s * cofactor S Y j χ s := by
  unfold extended
  rw [shortMark_sum hT hY, primeSum, cofactor, mul_assoc, neg_mul, ← mul_neg, sum_mul,
    ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  rw [mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [coeff_mul hS hT hd hp (block_pos hY hn), neg_mul]

theorem transform_factor (hS : BandBounds S P D H) (hT : BandBounds T P Q H)
    (hd : Disjoint S T) (hY : 0 < Y)
    (j : ℕ) (χ : DirichletCharacter ℂ q) (τ t : ℝ) :
    ‖series (block (Q * Y) 8) (extended S T Y j χ τ) (pos (Q * Y)) t‖ =
      (mass T)⁻¹ * ‖primeSum T χ (τ + t)‖ * ‖cofactor S Y j χ (τ + t)‖ := by
  have he : series (block (Q * Y) 8) (extended S T Y j χ τ) (pos (Q * Y)) t =
      osc t (128 * Real.pi - Real.log (Q * Y)) *
      ∑ n ∈ block (Q * Y) 8, extended S T Y j χ (τ + t) n := by
    rw [series, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [show pos (Q * Y) n = (128 * Real.pi - Real.log (Q * Y)) + Real.log n by unfold pos; ring,
      osc_add]
    simp only [extended, coeff, osc_add_left]
    ring
  rw [he, shortMark_factor hS hT hd hY, norm_mul, norm_osc, one_mul, norm_mul, norm_mul,
    norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg hT.mass_pos.le]

theorem coeff_series (S : Finset ℕ) (Y : ℝ) (j : ℕ) (χ : DirichletCharacter ℂ q)
    (τ t : ℝ) :
    cofactor S Y j χ (τ + t) =
      series (block Y 4) (coeff S j χ τ) (fun i => Real.log i) t := by
  simp only [cofactor, coeff, osc_add_left, series, mul_assoc]

end Chowla.Mellin
