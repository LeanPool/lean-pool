/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113PhysicalInput
public import LeanPool.FiniteStrictKMSLocality.C113HarmonicKernel

/-! C113 Physical Completion for the selected C113 scope. -/

@[expose] public section


open Matrix
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace C113Physical

/-- The canonical thermal completion of the physical intensity. -/
def completion (N : ℕ) : Op N :=
  C113.thermalCompletion (C113.gibbsMass 4 (energy (N := N))) (intensity N)
/-- The harmonic-sum lower bound for the physical completion norm. -/
def lowerBound (N : ℕ) : ℝ :=
  (Real.tanh 1 / 4) * ((harmonic N : ℝ) - (N : ℝ) / (N + 1))

lemma completion_hermitian (N : ℕ) : (completion N).IsHermitian :=
  C113.thermalCompletion_hermitian _ (intensity_posDef N).isHermitian

lemma completion_block (N : ℕ) (p q : Fin (N + 1)) :
    completion N (wall N p) (wall N q) =
      if p = q then 0 else
        ((-Real.tanh (energy (wall N p) - energy (wall N q)) /
          (8 * ((p.val : ℝ) - q.val)) : ℝ) : ℂ) := by
  rw [completion, C113.thermalCompletion_eq_tanh]
  change (Complex.I / 2) *
      (Real.tanh (4 * (energy (wall N p) - energy (wall N q)) / 4) : ℂ) *
        intensity N (wall N p) (wall N q) = _
  rw [show 4 * (energy (wall N p) - energy (wall N q)) / 4 =
      energy (wall N p) - energy (wall N q) by ring]
  by_cases hpq : p = q
  · subst q
    simp
  · have hpqv : p.val ≠ q.val := fun h => hpq (Fin.ext h)
    have hpqr : (p.val : ℝ) - q.val ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpqv)
    have hpqc : (p.val : ℂ) - q.val ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpqv)
    have hone : (1 : Op N) (wall N p) (wall N q) = 0 :=
      Matrix.one_apply_ne ((wall_injective N).ne hpq)
    have hA : amplificationInput N (wall N p) (wall N q) =
        Complex.I / ((p.val : ℂ) - q.val) := by
      rw [amplificationInput_block]
      simp only [finiteHilbert, C113Hilbert.hilbert,
        show (p.val : ℤ) ≠ (q.val : ℤ) by exact_mod_cast hpqv,
        ite_false, Int.cast_natCast]
    have hi : intensity N (wall N p) (wall N q) =
        (1 / 4 : ℂ) * (Complex.I / ((p.val : ℂ) - q.val)) := by
      simp only [intensity, Matrix.add_apply, Matrix.smul_apply, hone, zero_add, hA]
      norm_num [Complex.real_smul]
    rw [hi, ite_eq_right hpq]
    push_cast
    field_simp [hpqc]
    ring_nf
    simp [Complex.I_sq]


lemma completion_block_re (N : ℕ) (p q : Fin (N + 1)) :
    (completion N (wall N p) (wall N q)).re =
      if p = q then 0 else
        -Real.tanh (energy (wall N p) - energy (wall N q)) /
          (8 * ((p.val : ℝ) - q.val)) := by
  rw [completion_block]
  split_ifs <;> simp only [Complex.zero_re, Complex.ofReal_re]

lemma reciprocalKernel_symm {n : ℕ} (p q : Fin n) :
    reciprocalKernel p q = reciprocalKernel q p := by
  simp only [reciprocalKernel, eq_comm, abs_sub_comm]

lemma completion_entry_bound_ordered {N : ℕ} (p q : Fin (N + 1))
    (hpq : q.val < p.val) :
    (Real.tanh 1 / 8) * reciprocalKernel p q ≤
      -(completion N (wall N p) (wall N q)).re := by
  have hne : p ≠ q := by intro h; subst q; omega
  have hd : (0 : ℝ) < (p.val : ℝ) - q.val := by
    have hr : (q.val : ℝ) < p.val := by exact_mod_cast hpq
    linarith
  have hd1 : (1 : ℝ) ≤ (p.val : ℝ) - q.val := by
    have hn : q.val + 1 ≤ p.val := by omega
    have hr : (q.val : ℝ) + 1 ≤ p.val := by exact_mod_cast hn
    linarith
  have ht : Real.tanh 1 ≤ Real.tanh (energy (wall N p) - energy (wall N q)) :=
    tanh_monotone (hd1.trans (energy_wall_gap p q hpq))
  rw [completion_block_re, ite_eq_right hne, reciprocalKernel, ite_eq_right hne,
    abs_of_pos hd]
  rw [neg_div, neg_neg]
  have hmul : (Real.tanh 1 / 8) * (1 / ((p.val : ℝ) - q.val)) =
      Real.tanh 1 / (8 * ((p.val : ℝ) - q.val)) := by
    rw [div_mul_div_comm]
    ring
  rw [hmul]
  exact div_le_div_of_nonneg_right ht (by positivity)

lemma completion_entry_bound (N : ℕ) (p q : Fin (N + 1)) :
    (Real.tanh 1 / 8) * reciprocalKernel p q ≤
      -(completion N (wall N p) (wall N q)).re := by
  by_cases he : p = q
  · subst q
    simp [reciprocalKernel, completion_block_re]
  · rcases lt_or_gt_of_ne (show p.val ≠ q.val from fun h => he (Fin.ext h)) with h | h
    · have hb := completion_entry_bound_ordered q p h
      have hh := congrArg (fun A : Op N => (A (wall N p) (wall N q)).re)
        (completion_hermitian N).eq
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_re] at hh
      rw [← hh, reciprocalKernel_symm]
      exact hb
    · exact completion_entry_bound_ordered p q h

end C113Physical
