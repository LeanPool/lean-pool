/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Divisors.Caps
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # CRT -/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

/-- Any integer translate of a complete-period count loses at most one
at either endpoint. -/
lemma abs_sum_dvd (z : ℤ) (n : ℕ) {d : ℕ} (hd : 0 < d) :
    |(∑ i ∈ range n, if (d : ℤ) ∣ z + i then (1 : ℝ) else 0) - n * (d : ℝ)⁻¹| ≤ 1 := by
  refine abs_le.mpr ⟨?_, by linarith only [Divisors.sum_shift_dvd_le z n hd]⟩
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
  have hv : ∑ i ∈ range n, f (a + i) = ∑ i ∈ range (a + n), f i := by
    rw [sum_range_add, show ∑ i ∈ range a, f i = 0 by
      simp only [f, Swap.sum_dvd, Nat.div_eq_of_lt ha, Nat.cast_zero], zero_add]
  simp only [he]
  rw [hv]
  have h := (abs_le.mp (Swap.abs_sum_dvd_sub (a + n) hd)).1
  simp only [Nat.cast_add, div_eq_mul_inv, add_mul] at h
  exact h.trans (sub_le_sub_left (le_add_of_nonneg_left (by positivity)) _)

variable {κ : Type} [Fintype κ]

/-- Indicator that every shifted position is divisible by its designated modulus. -/
def event (d : κ → ℕ) (z : κ → ℤ) (x : ℤ) : ℝ :=
  ∏ i, if (d i : ℤ) ∣ x + z i then (1 : ℝ) else 0

lemma event_yes {d : κ → ℕ} {z : κ → ℤ} {x : ℤ}
    (h : ∀ i, (d i : ℤ) ∣ x + z i) : event d z x = 1 := prod_eq_one fun i _ => ite_eq_left (h i)

lemma event_no {d : κ → ℕ} {z : κ → ℤ} {x : ℤ}
    (h : ¬ ∀ i, (d i : ℤ) ∣ x + z i) : event d z x = 0 := by
  push Not at h
  obtain ⟨i, hi⟩ := h
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

lemma event_nonneg (d : κ → ℕ) (z : κ → ℤ) (x : ℤ) :
    0 ≤ event d z x := prod_nonneg fun i _ => by split <;> simp

omit [Fintype κ] in
lemma exists_solution [Finite κ] {d : κ → ℕ} (hd : ∀ i, 0 < d i)
    (hco : Pairwise (Function.onFun Nat.Coprime d)) (z : κ → ℤ) :
    ∃ x : ℤ, ∀ i, (d i : ℤ) ∣ x + z i := by
  let _ := Fintype.ofFinite κ
  let a (i : κ) := ((-z i) % (d i : ℤ)).toNat
  obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset a d univ
    (fun i _ => (hd i).ne') (fun _ _ _ _ h => hco h)
  refine ⟨x, ?_⟩
  intro i
  have he := Int.natCast_modEq_iff.mpr (hx i (mem_univ _))
  unfold a at he
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (hd i).ne'))] at he
  simpa only [sub_neg_eq_add] using
    Int.modEq_iff_dvd.mp (he.trans (Int.mod_modEq _ _)).symm

lemma event_crt {d : κ → ℕ} (hd : ∀ i, 0 < d i)
    (hco : Pairwise (Function.onFun Nat.Coprime d)) (z : κ → ℤ) :
    ∃ r : ℤ, ∀ x, event d z x =
      if ((↑(∏ i, d i) : ℤ) ∣ x - r) then (1 : ℝ) else 0 := by
  obtain ⟨r, hr⟩ := exists_solution hd hco z
  refine ⟨r, ?_⟩
  intro x
  by_cases h : ∀ i, (d i : ℤ) ∣ x + z i
  · rw [event_yes h, eq_comm]
    apply ite_eq_left
    rw [Nat.cast_prod]
    apply prod_dvd_of_coprime (fun i _ j _ hij => (hco hij).isCoprime)
    intro i _
    simpa only [add_sub_add_right_eq_sub] using dvd_sub (h i) (hr i)
  · rw [event_no h, eq_comm]
    apply ite_eq_right
    intro hx
    apply h
    intro i
    have hdx := (Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem d (mem_univ i))).trans hx
    rw [show x + z i = x - r + (r + z i) by abel]
    exact dvd_add hdx (hr i)

lemma abs_sum_event_crt {d : κ → ℕ} (hd : ∀ i, 0 < d i)
    (hco : Pairwise (Function.onFun Nat.Coprime d)) (z : κ → ℤ) (a : ℤ) (n : ℕ) :
    |(∑ t ∈ range n, event d z (a + t)) - n * ((↑(∏ i, d i) : ℝ)⁻¹)| ≤ 1 := by
  obtain ⟨r, hr⟩ := event_crt hd hco z
  simp only [hr, add_sub_right_comm a _ r]
  exact abs_sum_dvd (a - r) n (prod_pos fun i _ => hd i)

end Chowla.MarkedArithmetic
