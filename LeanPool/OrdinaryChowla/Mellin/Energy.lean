/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Mellin.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weighted Mellin mean squares on the finite grid -/

@[expose] public noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

open Complex (norm_conj)

theorem shifted_grid_tail (m : ℕ) (τ : ℝ) :
    ∑ z ∈ grid m, tailWeight (τ + time z) ≤ 131072 * (m : ℝ) := by
  rw [grid, sum_product]
  calc
    _ ≤ ∑ _k ∈ range m, (131072 : ℝ) := by
      refine sum_le_sum fun k _ => ?_
      calc
        _ ≤ ∑ l ∈ range m, 16384 * tailWeight ((128 * τ + k) - l) := by
          refine sum_le_sum fun l _ => ?_
          have he : τ + time (k, l) = ((128 * τ + k) - l) / 128 := by rw [time]; ring
          rw [he]
          unfold tailWeight
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128), ← mul_div_assoc, mul_one,
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [abs_nonneg (128 * τ + k - l)]
        _ ≤ 131072 := by
          rw [← mul_sum]
          linarith [(range_localBound m).sum_tail (128 * τ + k)]
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

theorem nat_localBound (S : Finset ℕ) : LocalBound S (fun n => (n : ℝ)) 2 := by
  intro a
  let m := S.sup id + 1
  have hs : S ⊆ range m :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))).trans
    (range_localBound m a)

theorem weighted_energy (S : Finset ℕ) (w : ℕ → ℂ) {Y : ℝ} {m : ℕ}
    (hY : 0 < Y) (hm : Y ≤ (m : ℝ))
    (hS : ∀ n ∈ S, Y / 10 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 10 * Y) :
    ∑ z ∈ grid m, ‖series S w (fun i => Real.log i) (time z)‖^2 ≤
      10 ^ 9 * (m : ℝ) ^ 2 * ∑ n ∈ S, ‖w n‖^2 := by
  let c := (5121 * (m : ℝ)) ^ 2
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  let F := fun i j : ℕ => ‖w i‖^2 * (c * tailWeight ((i : ℝ) - j))
  have hF : (∑ i ∈ S, ∑ j ∈ S, F i j) ≤ 10 ^ 9 * (m : ℝ) ^ 2 * ∑ n ∈ S, ‖w n‖^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    dsimp only [F]
    rw [← mul_sum, ← mul_sum, mul_comm _ (‖w i‖^2)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left ((nat_localBound S).sum_tail (i : ℝ)) hc).trans ?_
    dsimp only [c]
    nlinarith [sq_nonneg (m : ℝ)]
  let f := fun i : ℕ => Real.log i
  have heq : (∑ z ∈ grid m, ‖series S w f (time z)‖ ^ 2) =
      ‖∑ z ∈ grid m, series S w f (time z) * conj (series S w f (time z))‖ := by
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [heq, grid_series]
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, (F i j + F j i) / 2 := by
      refine norm_sum_le_of_le _ fun i hi => norm_sum_le_of_le _ fun j hj => ?_
      rw [norm_mul, norm_mul, norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (fejer_nonneg _ _)]
      refine (mul_le_mul_of_nonneg_left (kernel_decay_on_scale hY hm (hS i hi) (hS j hj))
        (by positivity : (0 : ℝ) ≤ ‖w i‖ * ‖w j‖)).trans ?_
      have htail : tailWeight ((j : ℝ) - i) = tailWeight ((i : ℝ) - j) := by
        rw [tailWeight, tailWeight, abs_sub_comm]
      dsimp only [F]
      rw [htail]
      have hw : ‖w i‖ * ‖w j‖ ≤ (‖w i‖^2 + ‖w j‖^2) / 2 := by
        nlinarith [sq_nonneg (‖w i‖ - ‖w j‖)]
      refine (mul_le_mul_of_nonneg_right hw (mul_nonneg hc (tailWeight_nonneg _))).trans ?_
      exact le_of_eq (by ring)
    _ ≤ _ := by
      simp only [← sum_div, sum_add_distrib]
      rw [sum_comm (f := fun i j => F j i)]
      linarith only [hF]

end Chowla.Mellin
