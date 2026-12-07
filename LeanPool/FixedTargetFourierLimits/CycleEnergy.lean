/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Tactic

/-! Cycle Energy for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

namespace C153.CycleEnergy

/-- Forward oriented closed-polygon quadratic form. -/
def form (m : ℕ) (z : ℕ → ℂ) : ℂ :=
  ∑ i ∈ range m, conj (z i) * (z (i + 1) - z i)

/-- Sum of squared edge lengths. -/
def energy (m : ℕ) (z : ℕ → ℂ) : ℝ :=
  ∑ i ∈ range m, Complex.normSq (z (i + 1) - z i)

lemma step_re (a b : ℂ) :
    2 * (conj a * (b - a)).re =
      Complex.normSq b - Complex.normSq a - Complex.normSq (b - a) := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im, Complex.normSq_apply]
  ring

/-- Twice the oriented area of two edge vectors is bounded by their energies. -/
lemma cross_abs_le (a b : ℂ) :
    |(conj a * b).im| ≤ (Complex.normSq a + Complex.normSq b) / 2 := by
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  apply abs_le.mpr
  constructor
  · nlinarith [sq_nonneg (a.re + b.im), sq_nonneg (a.im - b.re)]
  · nlinarith [sq_nonneg (a.re - b.im), sq_nonneg (a.im + b.re)]

lemma triangle_weight (m : ℕ) (a : ℕ → ℝ) :
    (∑ i ∈ range m, ∑ j ∈ range i, (a j + a i)) =
      ((m : ℝ) - 1) * ∑ i ∈ range m, a i := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [sum_range_succ, ih, sum_add_distrib]
      simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      rw [sum_range_succ]
      ring

lemma translated_form (m : ℕ) (z : ℕ → ℂ) (hclosed : z m = z 0) :
    form m z =
      ∑ i ∈ range m, conj (z i - z 0) * (z (i + 1) - z i) := by
  have htel : ∑ i ∈ range m, (z (i + 1) - z i) = 0 := by
    rw [sum_range_sub, hclosed, sub_self]
  have hsum :
      (∑ i ∈ range m, conj (z i - z 0) * (z (i + 1) - z i)) =
        form m z - conj (z 0) * ∑ i ∈ range m, (z (i + 1) - z i) := by
    simp only [map_sub, sub_mul]
    rw [sum_sub_distrib, ← mul_sum]
    rfl
  rw [htel, mul_zero, sub_zero] at hsum
  exact hsum.symm

/-- Exact dissipation identity, including repeated vertices and degenerate cycles. -/
theorem neg_re_eq_half_energy (m : ℕ) (z : ℕ → ℂ) (hclosed : z m = z 0) :
    -(form m z).re = energy m z / 2 := by
  have hstep :
      2 * (form m z).re =
        (∑ i ∈ range m, (Complex.normSq (z (i + 1)) - Complex.normSq (z i))) -
          energy m z := by
    simp only [form, Complex.re_sum, mul_sum, energy, ← sum_sub_distrib]
    exact sum_congr rfl (fun i _ => step_re (z i) (z (i + 1)))
  rw [sum_range_sub (fun i => Complex.normSq (z i)) m, hclosed, sub_self, zero_sub] at hstep
  linarith

/-- The area expansion of the translated closed polygon into unordered increment pairs. -/
lemma im_form_eq_triangle (m : ℕ) (z : ℕ → ℂ) (hclosed : z m = z 0) :
    (form m z).im =
      ∑ i ∈ range m, ∑ j ∈ range i,
        (conj (z (j + 1) - z j) * (z (i + 1) - z i)).im := by
  rw [translated_form m z hclosed, Complex.im_sum]
  apply sum_congr rfl
  intro i hi
  rw [← sum_range_sub z i, map_sum, sum_mul, Complex.im_sum]

/-- A rate-independent sector estimate for every complex closed m-gon.
No simplicity, convexity or nonzero-edge assumption is required. -/
theorem abs_im_le_length_sub_one_neg_re (m : ℕ) (z : ℕ → ℂ)
    (hclosed : z m = z 0) :
    |(form m z).im| ≤ ((m : ℝ) - 1) * (-(form m z).re) := by
  rw [im_form_eq_triangle m z hclosed, neg_re_eq_half_energy m z hclosed]
  calc
    |∑ i ∈ range m, ∑ j ∈ range i,
        (conj (z (j + 1) - z j) * (z (i + 1) - z i)).im| ≤
        ∑ i ∈ range m, ∑ j ∈ range i,
          |(conj (z (j + 1) - z j) * (z (i + 1) - z i)).im| := by
      exact le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum (fun i _ => abs_sum_le_sum_abs _ _))
    _ ≤ ∑ i ∈ range m, ∑ j ∈ range i,
        (Complex.normSq (z (j + 1) - z j) +
          Complex.normSq (z (i + 1) - z i)) / 2 := by
      exact sum_le_sum (fun i _ => sum_le_sum (fun j _ => cross_abs_le _ _))
    _ = ((m : ℝ) - 1) * (energy m z / 2) := by
      simp_rw [← sum_div]
      rw [triangle_weight]
      unfold energy
      ring

lemma neg_re_nonneg (m : ℕ) (z : ℕ → ℂ) (hclosed : z m = z 0) :
    0 ≤ -(form m z).re := by
  rw [neg_re_eq_half_energy m z hclosed]
  exact div_nonneg (sum_nonneg (fun i _ => Complex.normSq_nonneg _)) (by norm_num)

/-- At most N edges gives the convenient uniform N bound. -/
theorem abs_im_le_states_neg_re (m N : ℕ) (z : ℕ → ℂ)
    (hclosed : z m = z 0) (hsize : m ≤ N) :
    |(form m z).im| ≤ (N : ℝ) * (-(form m z).re) := by
  have hcoeff : (m : ℝ) - 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : (m : ℤ) - 1 ≤ N)
  exact le_trans (abs_im_le_length_sub_one_neg_re m z hclosed)
    (mul_le_mul_of_nonneg_right hcoeff (neg_re_nonneg m z hclosed))

/-- The reverse flux form: the target is conjugated and the source's square is subtracted. -/
def reverseForm (m : ℕ) (z : ℕ → ℂ) : ℂ :=
  ∑ i ∈ range m, (conj (z (i + 1)) * z i - conj (z i) * z i)

lemma reverseForm_eq_conj (m : ℕ) (z : ℕ → ℂ) :
    reverseForm m z = conj (form m z) := by
  unfold reverseForm form
  rw [map_sum]
  apply sum_congr rfl
  intro i hi
  simp only [map_mul, map_sub, starRingEnd_self_apply]
  ring

/-- Conjugation preserves dissipation and the absolute imaginary part. -/
theorem reverse_abs_im_le_states_neg_re (m N : ℕ) (z : ℕ → ℂ)
    (hclosed : z m = z 0) (hsize : m ≤ N) :
    |(reverseForm m z).im| ≤ (N : ℝ) * (-(reverseForm m z).re) := by
  simpa [reverseForm_eq_conj, Complex.conj_re, Complex.conj_im, abs_neg] using
    abs_im_le_states_neg_re m N z hclosed hsize


end C153.CycleEnergy
