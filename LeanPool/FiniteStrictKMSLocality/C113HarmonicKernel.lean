/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113DiagonalGibbs
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! C113 Harmonic Kernel for the selected C113 scope. -/

@[expose] public section


open scoped BigOperators
noncomputable section
namespace C113Physical

/-- The reciprocal distance between distinct indices, with zero diagonal. -/
def reciprocalKernel {n : ℕ} (p q : Fin n) : ℝ :=
  if p = q then 0 else 1 / |(p.val : ℝ) - q.val|

lemma reciprocalKernel_zero (n : ℕ) : reciprocalKernel (0 : Fin (n + 1)) 0 = 0 := by
  simp [reciprocalKernel]
lemma reciprocalKernel_zero_succ {n : ℕ} (q : Fin n) :
    reciprocalKernel (0 : Fin (n + 1)) q.succ = 1 / (q.val + 1 : ℝ) := by
  rw [reciprocalKernel, ite_eq_right (Ne.symm (Fin.succ_ne_zero q))]
  simp only [Fin.val_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
    zero_sub, abs_neg]
  rw [abs_of_nonneg (by positivity : 0 ≤ (q.val : ℝ) + 1)]
lemma reciprocalKernel_succ_zero {n : ℕ} (p : Fin n) :
    reciprocalKernel p.succ (0 : Fin (n + 1)) = 1 / (p.val + 1 : ℝ) := by
  simp [reciprocalKernel, abs_of_nonneg (by positivity : 0 ≤ (p.val : ℝ) + 1)]
lemma reciprocalKernel_succ_succ {n : ℕ} (p q : Fin n) :
    reciprocalKernel p.succ q.succ = reciprocalKernel p q := by
  simp only [reciprocalKernel, Fin.succ_inj, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  congr 2
  ring_nf

lemma harmonic_eq_fin (N : ℕ) :
    (harmonic N : ℝ) = ∑ p : Fin N, 1 / (p.val + 1 : ℝ) := by
  have hs := Fin.sum_univ_eq_sum_range (fun k : ℕ => 1 / (k + 1 : ℝ)) N
  rw [hs]
  simp [harmonic, one_div]

lemma reciprocalKernel_sum (N : ℕ) :
    (∑ p : Fin (N + 1), ∑ q : Fin (N + 1), reciprocalKernel p q) =
      2 * (((N : ℝ) + 1) * (harmonic N : ℝ) - N) := by
  induction N with
  | zero => simp [reciprocalKernel, harmonic_zero]
  | succ N ih =>
    have hz : (∑ q : Fin (N + 2), reciprocalKernel 0 q) = (harmonic (N + 1) : ℝ) := by
      rw [Fin.sum_univ_succ]
      simp only [reciprocalKernel_zero, reciprocalKernel_zero_succ, zero_add]
      exact (harmonic_eq_fin _).symm
    have hr (p : Fin (N + 1)) :
        (∑ q : Fin (N + 2), reciprocalKernel p.succ q) =
          1 / (p.val + 1 : ℝ) + ∑ q : Fin (N + 1), reciprocalKernel p q := by
      rw [Fin.sum_univ_succ]
      simp only [reciprocalKernel_succ_zero, reciprocalKernel_succ_succ]
    rw [Fin.sum_univ_succ, hz]
    simp_rw [hr]
    rw [Finset.sum_add_distrib, ← harmonic_eq_fin, ih, harmonic_succ]
    push_cast
    have hN : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

lemma tanh_double_exp (x : ℝ) :
    Real.tanh x = (Real.exp (2 * x) - 1) / (1 + Real.exp (2 * x)) := by
  have h := C113.exp_ratio_tanh 0 (2 * x)
  norm_num at h
  exact h.symm

lemma tanh_monotone : Monotone Real.tanh := by
  intro x y hxy
  rw [tanh_double_exp, tanh_double_exp]
  have he := Real.exp_le_exp.mpr (by linarith : 2 * x ≤ 2 * y)
  have hx := Real.exp_pos (2 * x)
  have hy := Real.exp_pos (2 * y)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

lemma tanh_one_pos : 0 < Real.tanh 1 := by
  rw [tanh_double_exp]
  apply div_pos
  · exact sub_pos.mpr (by simp)
  · positivity

end C113Physical
