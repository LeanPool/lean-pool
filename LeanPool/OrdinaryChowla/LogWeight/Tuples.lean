/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LogWeight.Division
public import LeanPool.OrdinaryChowla.Levels.Marks
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Ordered tuple marks and the sharp Dirichlet polynomial

Repeated primes are retained. After removing the full tuple product,
the reciprocal weights sum to the exact normalizing factor.
-/

@[expose] public noncomputable section
open Finset Filter Complex
open scoped ArithmeticFunction.vonMangoldt
namespace Chowla.LogWeight

open Chowla.Levels
variable {q j a b : ℕ} {χ : DirichletCharacter ℂ q} {c : ℂ} {C X s : ℝ}
    {S : Finset ℕ}

/-- Divisor given by the product of the entries of the tuple. -/
def divisor (v : Fin j → ↥S) : ℕ := ∏ i, (v i : ℕ)

theorem reciprocal (S : Finset ℕ) (j : ℕ) :
    (∑ v : Fin j → ↥S, (divisor v : ℝ)⁻¹) = Band.mass S ^ j := by
  have he : Band.mass S = ∑ p : ↥S, ((p : ℕ) : ℝ)⁻¹ := by
    rw [Band.mass, ← sum_attach, attach_eq_univ]
    simp only [one_div]
  calc
    _ = ∏ _i : Fin j, ∑ p : ↥S, ((p : ℕ) : ℝ)⁻¹ := by
      rw [Fintype.prod_sum]
      simp only [divisor, Nat.cast_prod, prod_inv_distrib]
    _ = _ := by rw [← he, prod_const, card_univ, Fintype.card_fin]

theorem expansion (χ : DirichletCharacter ℂ q) (s : ℝ) (S : Finset ℕ) (j a b : ℕ) :
    (∑ n ∈ Icc a b, (L n : ℂ) * χ n * (Band.ν S j n : ℂ) * (n : ℂ) ^ ((s : ℂ) * I)) =
    (((Band.mass S)⁻¹ ^ j : ℝ) : ℂ) *
      ∑ v : Fin j → ↥S, ∑ n ∈ Icc a b with divisor v ∣ n, sequence χ s n := by
  simp_rw [sum_filter]
  rw [sum_comm (s := (univ : Finset (Fin j → ↥S))), mul_sum]
  refine sum_congr rfl fun n _ => ?_
  have he : (Band.count S j n : ℂ) * sequence χ s n =
      ∑ v : Fin j → ↥S, if divisor v ∣ n then sequence χ s n else 0 := by
    rw [Band.count, ofReal_sum, sum_mul]
    refine sum_congr rfl fun v _ => ?_
    unfold divisor
    split <;> simp
  rw [← he, Band.ν, ofReal_mul]
  unfold sequence coeff phase
  ring

theorem Large.marked (h : Large C X) (hsave : Saving χ c (C * q ^ 2))
    (hq : (q : ℝ) ≤ (Real.log X) ^ (1 / 100 : ℝ)) (hs : |s| ≤ (Real.log X) ^ (1 / 100 : ℝ))
    (hd : ∀ v : Fin j → ↥S, 0 < divisor v)
    (hdx : ∀ v : Fin j → ↥S, (divisor v : ℝ) ≤ X ^ (1 / 10 : ℝ))
    (ha : 1 ≤ a) (hb : X ^ (1 / 2 : ℝ) ≤ (b : ℝ)) :
    ‖∑ n ∈ Icc a b, (L n : ℂ) * χ n * (Band.ν S j n : ℂ) * (n : ℂ) ^ ((s : ℂ) * I)‖ ≤
      (b : ℝ) / (Real.log X) ^ (1 / 2 : ℝ) := by
  have hm : 0 ≤ Band.mass S := sum_nonneg fun i _ => by positivity
  have hm' : ((Band.mass S)⁻¹) ^ j * Band.mass S ^ j ≤ 1 := by
    rw [inv_pow]
    by_cases h₀ : Band.mass S ^ j = 0
    · simp [h₀]
    exact (inv_mul_cancel₀ h₀).le
  rw [expansion, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left
    (norm_sum_le_of_le _ (fun v _ => h.multiples hsave hq hs (hd v) (hdx v) ha hb))
    (by positivity)).trans ?_
  rw [← sum_mul, reciprocal, ← mul_assoc]
  have hl : 0 < Real.log X := (show (0 : ℝ) < 10 by norm_num).trans_le h.log
  exact mul_le_of_le_one_left (by positivity) hm'

theorem product_bounds {P : ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p ≤ 2 * P)
    (hj : (2 * (P : ℝ)) ^ j ≤ X ^ (1 / 10 : ℝ)) (v : Fin j → ↥S) :
    0 < divisor v ∧ (divisor v : ℝ) ≤ X ^ (1 / 10 : ℝ) := by
  refine ⟨prod_pos (fun i _ => (hp _ (v i).property).1.pos), ?_⟩
  unfold divisor
  rw [Nat.cast_prod]
  refine le_trans ?_ hj
  have he : (∏ _i : Fin j, (2 * (P : ℝ))) = (2 * (P : ℝ)) ^ j := by
    rw [prod_const, card_univ, Fintype.card_fin]
  exact (prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ =>
    show ((v i : ℕ) : ℝ) ≤ 2 * (P : ℝ) by exact_mod_cast (hp _ (v i).property).2)).trans_eq he

end Chowla.LogWeight
