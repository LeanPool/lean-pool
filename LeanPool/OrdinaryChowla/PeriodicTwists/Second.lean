/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.MarkedArithmetic.Bands
public import LeanPool.OrdinaryChowla.MarkedArithmetic.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Second moments for the Mellin windows -/

@[expose] public section
noncomputable section

/-! ## Positive initial segments of powers of the mark

The zero-shift system of congruences always contains zero. Including it
first, then subtracting it for each tuple, pays for the unit error in
the congruence count. No relation between the length of the interval
and the product of the prime band endpoints is needed.
-/

section

open Finset
open scoped BigOperators

namespace Chowla.PeriodicTwists
open MarkedArithmetic

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {A : ι → Finset ℕ} {P U H N : ℝ}

omit [DecidableEq ι] [DecidableEq κ] in
private theorem event_positive (h : Data A P U H N)
    (w : Tuple (rows κ A)) (n : ℕ) :
    ∑ t ∈ range n, event (row ((flatten κ A).symm w)) (fun _ => 0) (1 + t) ≤
      ((n : ℝ) + 1) * cost ∅ (primes w) := by
  have hsol (x : ℤ) (_ : ∀ k, (row ((flatten κ A).symm w) k : ℤ) ∣ x + (0 : ℤ)) :
      (rad (primes (flatten κ A ((flatten κ A).symm w))) : ℝ)⁻¹ ≤ cost ∅ (primes w) := by
    rw [Equiv.apply_symm_apply]
    exact cost_bound _ _ fun p hp => ((h.matrix κ).mem _ hp).1
  have hu := h.event_upper ((flatten κ A).symm w) (fun _ => 0) 0 (n + 1)
    (cost_nonneg ∅ (primes w)) hsol
  rw [sum_range_succ'] at hu
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add] at hu
  have h0 : event (row ((flatten κ A).symm w)) (fun _ => 0) 0 = 1 :=
    event_yes (fun _ => dvd_zero _)
  rw [h0, add_comm (1 : ℝ)] at hu
  simpa only [add_comm (1 : ℤ)] using (le_of_add_le_add_right hu)

omit [DecidableEq κ] in
theorem moment_positive (h : Data A P U H N) (n : ℕ) :
    moment A (fun _ : κ => 0) 1 n ≤
      ((n : ℝ) + 1) * (H * (U + Fintype.card (κ × ι))) ^ Fintype.card (κ × ι) := by
  classical
  have hm := h.matrix κ
  have hh := zero_le_one.trans h.hpos
  have hu := h.upos
  have he : raw A (fun _ : κ => 0) 1 n ≤ ((n : ℝ) + 1) *
      (U + Fintype.card (κ × ι)) ^ Fintype.card (κ × ι) := by
    refine (sum_le_sum (s := univ) (fun w _ => event_positive (κ := κ) h w n)).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [card_empty, Nat.cast_zero, add_zero] using
      sum_cost ∅ (rows κ A) h.upos hm.massLe
  rw [moment_eq]
  apply (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hm.combined_pos.le)).trans
  refine (mul_le_mul_of_nonneg_right hm.combined_inv_le (by positivity :
    0 ≤ ((n : ℝ) + 1) * (U + Fintype.card (κ × ι)) ^ Fintype.card (κ × ι))).trans_eq ?_
  rw [mul_pow]
  ring

omit [Fintype κ] [DecidableEq κ] in
theorem second_segment (h : Data A P U H N) (n : ℕ) :
    ∑ m ∈ Icc 1 n, ρ A (m : ℤ) ^ 2 ≤
      ((n : ℝ) + 1) * ((H * (U + 2 * Fintype.card ι)) ^ Fintype.card ι) ^ 2 := by
  have hu := moment_positive (κ := Fin 2) h n
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [moment, add_zero, prod_const, card_univ, Fintype.card_fin,
    Fintype.card_prod, Nat.cast_mul, Nat.cast_ofNat] at hu
  rw [← pow_mul, Nat.mul_comm _ 2]
  simpa only [Nat.cast_add, Nat.cast_one] using hu

end Chowla.PeriodicTwists

end

open Finset

namespace Chowla.PeriodicTwists
open MarkedArithmetic Levels

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : ι → Finset ℕ} {P H N c X U : ℝ}

theorem second_window (h : Data A P 2 H N) (hX : 1 ≤ X) (hc : 0 ≤ c) (hc8 : c ≤ 8)
    (hU : 3 * (H * (2 + 2 * Fintype.card ι)) ^ Fintype.card ι ≤ U) :
    ∑ n ∈ Icc ⌈X / 4⌉₊ ⌊c * X⌋₊, ρ A (n : ℤ) ^ 2 ≤ X * U ^ 2 := by
  have hx := zero_lt_one.trans_le hX
  have hh := zero_lt_one.trans_le h.hpos
  have h1 : 1 ≤ ⌈X / 4⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have h2 : (⌊c * X⌋₊:ℝ) + 1 ≤ 9 * X := by
    linarith [Nat.floor_le (mul_nonneg hc hx.le), mul_le_mul_of_nonneg_right hc8 hx.le]
  have hs : Icc ⌈X / 4⌉₊ ⌊c * X⌋₊ ⊆ Icc 1 ⌊c * X⌋₊ :=
    fun _ h => mem_Icc.mpr ⟨h1.trans (mem_Icc.mp h).1, (mem_Icc.mp h).2⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ?_
  refine (second_segment h _).trans ((mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hU 2) hx.le)
  apply le_of_eq
  ring

variable {S T : Finset ℕ} {Y Z : ℝ} {j : ℕ}

theorem second_nu (hS : BandBounds S P Y H) (hX : 1 ≤ X)
    (hU : 3 * (H * (2 + 2 * (j : ℝ))) ^ j ≤ U) :
    ∑ n ∈ Icc ⌈X / 4⌉₊ ⌊4 * X⌋₊, Band.ν S j n ^ 2 ≤ X * U ^ 2 := by
  have hu := second_window (hS.repeat j) hX (c := 4) (by norm_num) (by norm_num)
    (U := U) (by simpa only [Fintype.card_fin] using hU)
  simpa only [ρ_repeat] using hu

theorem second_joint (hS : BandBounds S P Y H) (hT : BandBounds T P Z H)
    (hd : Disjoint S T) (hYZ : Y ≤ Z) (hX : 1 ≤ X)
    (hU : 3 * (H * (2 + 2 * ((j : ℝ) + 1))) ^ (j + 1) ≤ U) :
    ∑ n ∈ Icc ⌈X / 4⌉₊ ⌊8 * X⌋₊, (Band.ν S j n * Band.mark T n) ^ 2 ≤ X * U ^ 2 := by
  have hu := second_window (hS.pair hT hYZ j 1) hX (c := 8) (by norm_num) (by norm_num)
    (U := U) (by simpa only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
      hU)
  simpa only [ρ_joint hS.prime hT.prime hd] using hu

end Chowla.PeriodicTwists
