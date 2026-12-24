/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Mellin.Intervals
public import LeanPool.OrdinaryChowla.MarkedArithmetic.Bands
public import LeanPool.OrdinaryChowla.PrimeTwist.FrequencyGrid
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact cofactorization with an extended convolution -/

@[expose] public noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin
open MarkedArithmetic Levels.Band

variable {Y Q P H X : ℝ} {S T : Finset ℕ} {q j : ℕ}

/-- Truncate only the cofactor variable. -/
def shortMark (T : Finset ℕ) (Y : ℝ) (n : ℕ) : ℝ :=
  (mass T)⁻¹ * ∑ p ∈ T, if p ∣ n ∧ n / p ∈ block Y 4 then (1 : ℝ) else 0

/-- The cofactor Dirichlet polynomial has these coefficients. -/
def coeff (S : Finset ℕ) (j : ℕ) (χ : DirichletCharacter ℂ q) (τ : ℝ) (n : ℕ) : ℂ :=
  (L n : ℂ) * χ n * (ν S j n : ℂ) * osc τ (Real.log n)

/-- Oscillatory coefficient with the additional short prime mark. -/
def extended (S T : Finset ℕ) (Y : ℝ) (j : ℕ)
    (χ : DirichletCharacter ℂ q) (τ : ℝ) (n : ℕ) : ℂ :=
  coeff S j χ τ n * (shortMark T Y n : ℂ)

/-- Sum of the twisted logarithmic phases over the prime set. -/
def primeSum (T : Finset ℕ) (χ : DirichletCharacter ℂ q) (τ : ℝ) : ℂ :=
  ∑ p ∈ T, χ p * osc τ (Real.log p)

/-- Sum of twisted coefficients over the cofactor block. -/
def cofactor (S : Finset ℕ) (Y : ℝ) (j : ℕ) (χ : DirichletCharacter ℂ q) (τ : ℝ) : ℂ :=
  ∑ n ∈ block Y 4, coeff S j χ τ n

theorem nu_nonneg (S : Finset ℕ) (j n : ℕ) : 0 ≤ ν S j n := by
  have h : 0 ≤ mass S := sum_nonneg (fun _ _ => by positivity)
  refine mul_nonneg (by positivity : 0 ≤ (mass S)⁻¹ ^ j) ?_
  exact sum_nonneg (fun _ _ => by split <;> simp)

theorem shortMark_bounds (T : Finset ℕ) (Y : ℝ) (n : ℕ) :
    0 ≤ shortMark T Y n ∧ shortMark T Y n ≤ mark T n := by
  have h : 0 ≤ mass T := sum_nonneg (fun _ _ => by positivity)
  refine ⟨mul_nonneg (inv_nonneg.mpr h) (sum_nonneg (fun _ _ => by split <;> simp)),
    mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => ?_) (inv_nonneg.mpr h)⟩
  split_ifs <;> norm_num
  tauto

theorem coeff_bound (χ : DirichletCharacter ℂ q) (S : Finset ℕ) (j : ℕ)
    (τ : ℝ) {n : ℕ} (hn : 0 < n) : ‖coeff S j χ τ n‖ ≤ ν S j n := by
  have hu : |L n| = 1 := by simp [L, ArithmeticFunction.liouville_apply hn.ne', abs_pow]
  simp only [coeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_osc, hu, one_mul,
    mul_one, abs_of_nonneg (nu_nonneg _ _ _)]
  exact mul_le_of_le_one_left (nu_nonneg _ _ _) (χ.norm_le_one _)

theorem extended_bound (χ : DirichletCharacter ℂ q) (S T : Finset ℕ) (Y : ℝ)
    (j : ℕ) (τ : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖extended S T Y j χ τ n‖ ≤ ν S j n * mark T n := by
  obtain ⟨hl, hu⟩ := shortMark_bounds T Y n
  rw [extended, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl]
  exact mul_le_mul (coeff_bound χ S j τ hn) hu hl (nu_nonneg _ _ _)

theorem extended_eq (hT : BandBounds T P Q H) (hY : 0 < Y)
    (S : Finset ℕ) (j : ℕ) (χ : DirichletCharacter ℂ q) (τ : ℝ)
    {n : ℕ} (hn : Q * Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 3 * (Q * Y)) :
    extended S T Y j χ τ n = tagged S T j n * χ n * (n : ℂ) ^ ((τ : ℂ) * Complex.I) := by
  have hq : 0 < Q := by linarith [hT.ppos, hT.ple]
  have hn' : n ≠ 0 := Nat.ne_of_gt (Nat.cast_pos.mp ((mul_pos hq hY).trans_le hn.1))
  have he : shortMark T Y n = mark T n := by
    unfold shortMark mark
    congr 1
    refine sum_congr rfl fun p hp => ?_
    by_cases hd : p ∣ n
    · rw [ite_eq_left hd]
      refine ite_eq_left ⟨hd, ?_⟩
      have hpos : (0 : ℝ) < p := Nat.cast_pos.mpr (hT.prime p hp).pos
      obtain ⟨hp₁, hp₂⟩ := hT.span p hp
      have he : (p : ℝ) * (↑(n / p) : ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' hd
      rw [mem_block (by positivity)]
      constructor
      · apply le_of_mul_le_mul_left _ hpos
        rw [he]
        nlinarith [hn.1]
      apply le_of_mul_le_mul_left _ hpos
      rw [he]
      nlinarith [hn.2]
    simp [hd]
  rw [extended, he, tagged, coeff, osc_log_nat τ hn']
  push_cast
  ring

end Chowla.Mellin
