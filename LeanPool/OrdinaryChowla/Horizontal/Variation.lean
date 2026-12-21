/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.ChartInterpolation

/-! # Freezing scalar polynomials on short integer intervals

The interpolation uses only integer sample values. Thus a horizontal
approximation on a block suffices, even without an ambient real window.
-/

@[expose] public noncomputable section

open Finset Polynomial
namespace Chowla.Horizontal
open PrimeTwist.Spectrum

variable {A h u : ℕ} {V Z : ℝ}

/-- Bound for the derivative obtained by summing weighted monomial derivatives. -/
def slope (A : ℕ) (Z : ℝ) : ℝ :=
  ∑ i ∈ range (A + 1), rowWeight A i * i * Z ^ (i - 1)

theorem slope_nonneg (A : ℕ) (hZ : 0 ≤ Z) : 0 ≤ slope A Z :=
  sum_nonneg fun i _ => mul_nonneg (mul_nonneg (rowWeight_nonneg A i)
    (Nat.cast_nonneg _)) (pow_nonneg hZ _)

theorem eval_diff {P : ℝ[X]} (hP : P.natDegree ≤ A)
    (hV : 0 ≤ V) (hv : ∀ i ∈ range (A + 1), |P.eval (i : ℝ)| ≤ V)
    {x y : ℝ} (hx : |x| ≤ Z) (hy : |y| ≤ Z) :
    |P.eval x - P.eval y| ≤ slope A Z * V * |x - y| := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP), eval_eq_sum_range' (Nat.lt_succ_of_le hP),
    ← sum_sub_distrib, slope, sum_mul, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← mul_sub, abs_mul]
  calc
    _ ≤ rowWeight A i * V * (|x - y| * i * Z ^ (i - 1)) := by
      apply mul_le_mul (interpolate_coeff hP hv i) _ (abs_nonneg _)
        (mul_nonneg (rowWeight_nonneg _ _) hV)
      exact (abs_pow_sub_pow_le x y i).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) (max_le hx hy) _) (by positivity))
    _ = _ := by ring

/-- Cost of replacing the varying horizontal coordinate by a constant on a short piece. -/
def freezeCost (A : ℕ) : ℝ :=
  (1 + slope A (2 * (A + 1))) * (2 * (A + 1))

theorem freezeCost_ge (A : ℕ) : 2 * ((A : ℝ) + 1) ≤ freezeCost A := by
  apply le_mul_of_one_le_left (by positivity : 0 ≤ 2 * ((A : ℝ) + 1))
  exact le_add_of_nonneg_right (slope_nonneg _ (by positivity))

theorem freezeCost_pos (A : ℕ) : 0 < freezeCost A :=
  (by positivity : 0 < 2 * ((A : ℝ) + 1)).trans_le (freezeCost_ge _)

theorem osc_long {P : ℝ[X]} (hP : P.natDegree ≤ A)
    (hh : A + 1 ≤ h) (hV : 0 ≤ V) (hv : ∀ n ∈ Ico u (u + h), |P.eval (n : ℝ)| ≤ V)
    {n m : ℕ} (hn : n ∈ Ico u (u + h)) (hm : m ∈ Ico u (u + h)) :
    |P.eval (n : ℝ) - P.eval (m : ℝ)| * h ≤ freezeCost A * V * |(n : ℝ) - m| := by
  let a := h / (A + 1)
  have ha : 0 < a := Nat.div_pos hh (Nat.succ_pos _)
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have ha1 : a * (A + 1) ≤ h := Nat.div_mul_le_self _ _
  have ha2 : h ≤ a * (2 * (A + 1)) := calc
    _ ≤ (a + 1) * (A + 1) :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mp (Nat.lt_succ_self a) |>.le
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  let Q := P.comp (C (u : ℝ) + C (a : ℝ) * X)
  have hQ : Q.natDegree ≤ A := by
    have hd : (C (u : ℝ) + C (a : ℝ) * X).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    exact natDegree_comp_le.trans ((Nat.mul_le_mul hP hd).trans (by simp))
  have hq : ∀ i ∈ range (A + 1), |Q.eval (i : ℝ)| ≤ V := by
    intro i hi
    have hin : u + a * i ∈ Ico u (u + h) :=
      mem_Ico.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left
        ((Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) ha).trans_le ha1) u⟩
    simpa [Q, eval_comp] using hv _ hin
  let Z : ℝ := 2 * ((A : ℝ) + 1)
  have hZ : (h : ℝ) ≤ a * Z := by unfold Z; exact_mod_cast ha2
  let v := fun n : ℕ => ((n : ℝ) - u) / a
  have vb (n : ℕ) (hn : n ∈ Ico u (u + h)) : |v n| ≤ Z := by
    obtain ⟨hl, hr⟩ := mem_Ico.mp hn
    have h₁ : (u : ℝ) ≤ n := by exact_mod_cast hl
    have h₂ : (n : ℝ) < (u : ℝ) + h := by exact_mod_cast hr
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr h₁) ha'.le), div_le_iff₀ ha']
    linarith
  have ve (n : ℕ) : Q.eval (v n) = P.eval (n : ℝ) := by
    simp only [Q, v, eval_comp, eval_add, eval_mul, eval_C, eval_X]
    congr 1
    field_simp
    ring
  have e := eval_diff hQ hV hq (vb _ hn) (vb _ hm)
  have eq : |v n - v m| = |(n : ℝ) - m|/a := by
    rw [show v n - v m = ((n : ℝ) - m) / a by unfold v; ring, abs_div, abs_of_pos ha']
  rw [ve, ve, eq] at e
  have hs := slope_nonneg A (by unfold Z; positivity : 0 ≤ Z)
  calc
    _ ≤ (slope A Z * V * (|(n : ℝ) - m|/a)) * (a * Z) :=
      mul_le_mul e hZ (by positivity) (by positivity)
    _ = slope A Z * Z * V * |(n : ℝ) - m| := by field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      apply mul_le_mul_of_nonneg_right _ hV
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (by unfold Z; positivity : 0 ≤ Z)

theorem oscillation {P : ℝ[X]} (hP : P.natDegree ≤ A)
    (hV : 0 ≤ V) (hv : ∀ n ∈ Ico u (u + h), |P.eval (n : ℝ)| ≤ V)
    {n m : ℕ} (hn : n ∈ Ico u (u + h)) (hm : m ∈ Ico u (u + h)) :
    |P.eval (n : ℝ) - P.eval (m : ℝ)| * h ≤ freezeCost A * V * |(n : ℝ) - m| := by
  by_cases hh : A + 1 ≤ h
  · exact osc_long hP hh hV hv hn hm
  by_cases he : n = m
  · simp [he]
  have h1 : 1 ≤ |(n : ℝ) - m| := by
    rcases lt_or_gt_of_ne he with hl | hl
    · have hi : (n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hl
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hi : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hl
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hh' : (h : ℝ) ≤ (A : ℝ) + 1 := by exact_mod_cast (lt_of_not_ge hh).le
  calc
    _ ≤ (V + V) * h :=
      mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hv _ hn) (hv _ hm)))
        (Nat.cast_nonneg _)
    _ = (2 * (h : ℝ)) * V := by ring
    _ ≤ freezeCost A * V := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hh' (by norm_num : (0 : ℝ) ≤ 2)).trans (freezeCost_ge A)) hV
    _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (freezeCost_pos _).le hV) h1

end Chowla.Horizontal
