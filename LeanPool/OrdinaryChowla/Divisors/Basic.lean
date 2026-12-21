/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Swap.Moments
public import LeanPool.OrdinaryChowla.Law.Actions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Divisor counts in the initial word construction

The counts are defined on all integers, allowing negative exterior shifts.
The interval estimates apply at every start, including starts near zero.
-/

@[expose] public section

noncomputable section
open Finset Chowla.Law

namespace Chowla.Divisors

/-- Sum of reciprocal divisors in `A`. -/
def mass (A : Finset ℕ) : ℝ := ∑ d ∈ A, (d : ℝ)⁻¹

/-- Number of members of `A` dividing the integer `z`. -/
def w (A : Finset ℕ) (z : ℤ) : ℝ :=
  ∑ d ∈ A, if (d : ℤ) ∣ z then 1 else 0

/-- Divisibility count after dividing each candidate divisor by `D`. -/
def wPlus (A : Finset ℕ) (D : ℕ) (z : ℤ) : ℝ :=
  ∑ d ∈ A, if ((d / D : ℕ) : ℤ) ∣ z then 1 else 0

/-- Divisor count normalized by reciprocal mass and restricted to the window `[U,V]`. -/
def W (A : Finset ℕ) (U V : ℝ) (z : ℤ) : ℝ :=
  if U ≤ w A z ∧ w A z ≤ V then w A z / mass A else 0

lemma mass_nonneg (A : Finset ℕ) : 0 ≤ mass A :=
  sum_nonneg fun _ _ => by positivity

lemma w_nonneg (A : Finset ℕ) (z : ℤ) : 0 ≤ w A z :=
  sum_nonneg fun _ _ => by split <;> simp

lemma wPlus_nonneg (A : Finset ℕ) (D : ℕ) (z : ℤ) : 0 ≤ wPlus A D z :=
  sum_nonneg fun _ _ => by split <;> simp

lemma w_le_wPlus (A : Finset ℕ) (D : ℕ) (z : ℤ) (hd : ∀ d ∈ A, D ∣ d) : w A z ≤ wPlus A D z := by
  apply sum_le_sum
  intro d hda
  have h : ((d / D : ℕ) : ℤ) ∣ d := by exact_mod_cast Nat.div_dvd_of_dvd (hd d hda)
  split
  · rename_i hz
    rw [ite_eq_left (dvd_trans h hz)]
  · split <;> simp

lemma W_nonneg (A : Finset ℕ) (U V : ℝ) (z : ℤ) : 0 ≤ W A U V z := by
  unfold W
  split
  · exact div_nonneg (w_nonneg _ _) (mass_nonneg _)
  · exact le_rfl

lemma W_le (A : Finset ℕ) (U V : ℝ) (z : ℤ) : W A U V z ≤ w A z / mass A := by
  unfold W
  split
  · exact le_rfl
  · exact div_nonneg (w_nonneg _ _) (mass_nonneg _)

lemma W_le_cap (A : Finset ℕ) (U : ℝ) {V : ℝ} (hV : 0 ≤ V) (z : ℤ) :
    W A U V z ≤ V / mass A := by
  unfold W
  split
  · rename_i h
    exact div_le_div_of_nonneg_right h.2 (mass_nonneg _)
  · exact div_nonneg hV (mass_nonneg _)

lemma w_le_card (A : Finset ℕ) (z : ℤ) : w A z ≤ A.card := by
  simpa [w, wPlus] using sum_le_card_nsmul A (fun d => if (d : ℤ) ∣ z then (1 : ℝ) else 0)
    1 (fun d _ => by split <;> simp)

lemma wPlus_le_card (A : Finset ℕ) (D : ℕ) (z : ℤ) : wPlus A D z ≤ A.card := by
  simpa [w, wPlus] using sum_le_card_nsmul A
    (fun d => if ((d / D : ℕ) : ℤ) ∣ z then (1 : ℝ) else 0)
    1 (fun d _ => by split <;> simp)

lemma w_nat (A : Finset ℕ) (n : ℕ) :
    w A n = ∑ d ∈ A, if d ∣ n then (1 : ℝ) else 0 := by
  simp only [w, Int.natCast_dvd_natCast]

lemma bdd_w (A : Finset ℕ) (z : ℕ → ℤ) : Bdd fun _ n => w A (z n) :=
  ⟨A.card, fun _ _ => by rw [abs_of_nonneg (w_nonneg _ _)]; exact w_le_card _ _⟩

lemma bdd_wPlus (A : Finset ℕ) (D : ℕ) (z : ℕ → ℤ) : Bdd fun _ n => wPlus A D (z n) :=
  ⟨A.card, fun _ _ => by rw [abs_of_nonneg (wPlus_nonneg _ _ _)]; exact wPlus_le_card _ _ _⟩

lemma I_w (u : Cut) (b : ℕ) (A : Finset ℕ) (ha : ∀ d ∈ A, 0 < d) :
    I u b (fun _ n => w A n) = b * mass A := by
  simp only [w_nat]
  rw [I_sum u b A (fun d _ n => if d ∣ n then (1 : ℝ) else 0)
    (fun d _ => Swap.bdd_dvd d), mass, mul_sum]
  exact sum_congr rfl fun d hd => Swap.I_dvd u b (ha d hd)

end Chowla.Divisors
