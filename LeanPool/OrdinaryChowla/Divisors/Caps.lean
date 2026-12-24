/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Divisors.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Caps -/

@[expose] public section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

lemma sum_shift_dvd_le (z : ℤ) (n : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ i ∈ range n, if (d : ℤ) ∣ z + i then (1 : ℝ) else 0) ≤
      n * (d : ℝ)⁻¹ + 1 := by
  let a := ((z - 1) % (d : ℤ)).toNat
  have h0 : 0 ≤ (z - 1) % (d : ℤ) := Int.emod_nonneg _ (by omega)
  have h1 : (z - 1) % (d : ℤ) < d := Int.emod_lt_of_pos _ (by omega)
  have ha : a < d := by unfold a; omega
  have he (i : ℕ) : (d : ℤ) ∣ z + i ↔ d ∣ a + i + 1 := by
    rw [← Int.natCast_dvd_natCast, Int.natCast_add, Int.natCast_add, Int.natCast_one,
      show (a : ℤ) = (z - 1) % (d : ℤ) from Int.toNat_of_nonneg h0, add_assoc]
    conv_lhs => rw [show z + (i : ℤ) = z - 1 + (i + 1) by omega]
    rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
    conv_lhs => rw [Int.add_emod]
    conv_rhs => rw [Int.add_emod, Int.emod_emod]
  let f (j : ℕ) := if d ∣ j + 1 then (1 : ℝ) else 0
  have h : (∑ i ∈ range n, f (a + i)) ≤ ∑ i ∈ range (a + n), f i := by
    rw [sum_range_add]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => by unfold f; split <;> simp)
  simp only [he]
  refine h.trans ?_
  dsimp only [f]
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Swap.sum_dvd, ← div_eq_mul_inv, ← div_self hp.ne', ← add_div, le_div_iff₀ hp]
  exact_mod_cast (Nat.div_mul_le_self (a + n) d).trans (show a + n ≤ n + d by omega)

lemma sum_w_le (A : Finset ℕ) (z : ℤ) (n : ℕ) {Q : ℕ} (hQ : 0 < Q)
    (ha : ∀ d ∈ A, Q ≤ d ∧ d < 2 * Q) :
    (∑ i ∈ range n, w A (z + i)) ≤ (n + 2 * (Q : ℝ)) * mass A := by
  unfold w mass
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun d hd => (sum_shift_dvd_le z n (hQ.trans_le (ha d hd).1)).trans ?_
  have h : (0 : ℝ) < d := by exact_mod_cast hQ.trans_le (ha d hd).1
  rw [add_mul]
  apply add_le_add le_rfl
  rw [← div_eq_mul_inv, one_le_div h]
  exact_mod_cast (ha d hd).2.le

lemma sum_wPlus_le (A : Finset ℕ) (D : ℕ) (z : ℤ) (n : ℕ) {Q : ℕ} (hQ : 0 < Q)
    (ha : ∀ d ∈ A, Q ≤ d ∧ d < 2 * Q) (hD : 0 < D) (hd : ∀ d ∈ A, D ∣ d) :
    (∑ i ∈ range n, wPlus A D (z + i)) ≤ ((D : ℝ) * n + 2 * Q) * mass A := by
  unfold wPlus mass
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun d hda => ?_
  have hdn : 0 < d := hQ.trans_le (ha d hda).1
  have h : (0 : ℝ) < d := by exact_mod_cast hdn
  have he : 0 < d / D := Nat.div_pos (Nat.le_of_dvd hdn (hd d hda)) hD
  refine (sum_shift_dvd_le z n he).trans ?_
  rw [Nat.cast_div (hd d hda) (by positivity : (D : ℝ) ≠ 0), inv_div, add_mul,
    show (n : ℝ) * (D / d : ℝ) = D * n * (d : ℝ)⁻¹ by ring]
  apply add_le_add le_rfl
  rw [← div_eq_mul_inv, one_le_div h]
  exact_mod_cast (ha d hda).2.le

lemma sum_W_le (A : Finset ℕ) (U V : ℝ) (z : ℤ) (n : ℕ) {Q : ℕ} (hQ : 0 < Q)
    (ha : ∀ d ∈ A, Q ≤ d ∧ d < 2 * Q) (hm : 0 < mass A) :
    (∑ i ∈ range n, W A U V (z + i)) ≤ n + 2 * (Q : ℝ) := by
  refine (sum_le_sum (s := range n) (fun i _ => W_le A U V (z + i))).trans ?_
  rw [← sum_div, div_le_iff₀ hm]
  exact sum_w_le _ _ _ hQ ha

end Chowla.Divisors
