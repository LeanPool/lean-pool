/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153DefectConv
/-! # Literal marked finite reset kernels and exact conditional reversibility -/

@[expose] public section

noncomputable section
open scoped BigOperators lp NNReal

namespace C153.FastDefect

open IntegerSmoothing FastSmoothing SlowParity

theorem bitWeight_total (p : ℝ) : (∑ b : Bool, bitWeight p b) = 1 := by
  simp [bitWeight]

theorem attemptMark_symm (b c : Bool) : attemptMark b c = attemptMark c b := by
  cases b <;> cases c <;> rfl

/-- Joint displacement and final-bit law of actual iid reset attempts,
conditional on the specified initial bit. Rows here index start then finish. -/
def kernel (p : ℝ) : ℕ → Bool → Bool → Mass
  | 0, b, c => if b = c then atom 0 else 0
  | n + 1, b, c =>
    ∑ d : Bool, bitWeight p d • shift (attemptMark b d : ℤ) (kernel p n d c)

theorem kernel_one (p : ℝ) (b c : Bool) :
    kernel p 1 b c = bitWeight p c • atom (attemptMark b c : ℤ) := by
  have h₀ (a : ℤ) : shift a (0 : Mass) = 0 := (shiftLinear a).map_zero
  cases b <;> cases c <;> simp [kernel, shift_atom, h₀]

/-- Concatenating two blocks of attempts has the literal convolution kernel
with the shared intermediate hidden bit. -/
theorem kernel_split (p : ℝ) (k n : ℕ) (b c : Bool) :
    kernel p (k + n) b c = ∑ d : Bool, conv (kernel p k b d) (kernel p n d c) := by
  induction k generalizing b with
  | zero => cases b <;> simp [kernel, conv_zero_left]
  | succ k ih =>
    rw [show k + 1 + n = k + n + 1 by omega, kernel]
    simp_rw [ih, shift_sum, Finset.smul_sum, ← conv_shift_left, ← conv_smul_left]
    rw [Finset.sum_comm]
    simp_rw [← conv_sum_left]
    rfl

/-- Reversal of the actual stationary reset word, proved from the genuine
one-attempt kernel and its composition rather than assumed as reciprocity. -/
theorem kernel_reversible (p : ℝ) (n : ℕ) (b c : Bool) :
    bitWeight p b • kernel p n b c = bitWeight p c • kernel p n c b := by
  induction n generalizing b c with
  | zero =>
    by_cases h : b = c
    · subst c; rfl
    · simp [kernel, h, Ne.symm h]
  | succ n ih =>
    conv_lhs => rw [kernel]
    conv_rhs => rw [kernel_split p n 1]
    simp_rw [Finset.smul_sum, kernel_one]
    apply Finset.sum_congr rfl
    intro d _
    rw [← shift_smul, ih d c, shift_smul, conv_smul_right, conv_comm (kernel p n c d),
      conv_atom_left, attemptMark_symm d b, smul_smul, smul_smul, mul_comm]

/-- The true displacement marginal with a fixed initial bit. -/
def startLaw (p : ℝ) (n : ℕ) (b : Bool) : Mass := ∑ c : Bool, kernel p n b c

theorem startLaw_zero (p : ℝ) (b : Bool) : startLaw p 0 b = atom 0 := by
  cases b <;> simp [startLaw, kernel]

theorem startLaw_succ (p : ℝ) (n : ℕ) (b : Bool) :
    startLaw p (n + 1) b =
      ∑ d : Bool, bitWeight p d • shift (attemptMark b d : ℤ) (startLaw p n d) := by
  unfold startLaw
  simp_rw [kernel]
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum, ← shift_sum]

theorem norm_kernel_le {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) (b c : Bool) :
    ‖kernel p n b c‖ ≤ 1 := by
  induction n generalizing b with
  | zero => by_cases h : b = c <;> simp [kernel, h]
  | succ n ih =>
    rw [kernel]
    apply (norm_sum_le _ _).trans
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (bitWeight_nonneg hp hp₁ _), norm_shift]
    calc
      _ ≤ ∑ d : Bool, bitWeight p d * 1 :=
        Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left (ih d) (bitWeight_nonneg hp hp₁ _)
      _ = _ := by rw [← Finset.sum_mul, bitWeight_total, mul_one]

theorem norm_startLaw_le {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) (b : Bool) :
    ‖startLaw p n b‖ ≤ 1 := by
  induction n generalizing b with
  | zero => rw [startLaw_zero, norm_atom]
  | succ n ih =>
    rw [startLaw_succ]
    apply (norm_sum_le _ _).trans
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (bitWeight_nonneg hp hp₁ _), norm_shift]
    calc
      _ ≤ ∑ d : Bool, bitWeight p d * 1 :=
        Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left (ih d) (bitWeight_nonneg hp hp₁ _)
      _ = _ := by rw [← Finset.sum_mul, bitWeight_total, mul_one]

/-- The conditional endpoint count uses each actual iid reset bit exactly
once. This identifies the ordered kernel law with the printed path count. -/
theorem startLaw_eq_word (p : ℝ) (n : ℕ) (b : Bool) :
    startLaw p n b =
      ∑ w : Fin n → Bool, independentWeight p w • atom (flipsFrom n b w : ℤ) := by
  induction n generalizing b with
  | zero => simp [startLaw_zero, independentWeight, flipsFrom]
  | succ n ih =>
    rw [startLaw_succ, ← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).sum_comp,
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro d _
    rw [ih, shift_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro w _
    change bitWeight p d • shift (attemptMark b d : ℤ)
      (independentWeight p w • atom (flipsFrom n d w : ℤ)) =
      independentWeight p (Fin.cons d w) • atom (flipsFrom (n + 1) b (Fin.cons d w) : ℤ)
    simp only [independentWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      flipsFrom, Fin.tail_cons, Nat.cast_add, shift_smul, shift_atom, smul_smul]

/-- Stationarizing the exact initial bit yields the already checked native
displacement law on (n+1) iid bits. -/
theorem atCount_stationary (p : ℝ) (n : ℕ) :
    atCount n p = ∑ b : Bool, bitWeight p b • startLaw p n b := by
  unfold atCount
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [startLaw_eq_word, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro w _
  change independentWeight p (Fin.cons b w) •
    atom (FastSmoothing.displacement n (Fin.cons b w) : ℤ) = _
  rw [displacement_eq_flipsFrom]
  simp only [independentWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons,
    smul_smul]

/-- The part of the conditional displacement difference before applying the first
unit difference. Only the first mark changes when the initial bit is changed. -/
def residualCount (p : ℝ) : ℕ → Mass
  | 0 => 0
  | n + 1 => bitWeight p false • startLaw p n false - bitWeight p true • startLaw p n true

theorem conditional_defect_count (p : ℝ) (n : ℕ) :
    startLaw p n true - startLaw p n false = diff (residualCount p n) := by
  cases n with
  | zero => simp [startLaw_zero, residualCount, diff, ← shiftLinear_apply]
  | succ n =>
    have ht (f g : Mass) : shift 1 (f - g) = shift 1 f - shift 1 g :=
      (shiftLinear 1).map_sub _ _
    rw [startLaw_succ, startLaw_succ]
    simp [attemptMark, residualCount, diff, ht, shift_smul]
    abel

theorem norm_residualCount_le {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    ‖residualCount p n‖ ≤ 1 := by
  cases n with
  | zero => simp [residualCount]
  | succ n =>
    unfold residualCount
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (bitWeight_nonneg hp hp₁ _), abs_of_nonneg (bitWeight_nonneg hp hp₁ _)]
    exact (add_le_add
      (mul_le_mul_of_nonneg_left (norm_startLaw_le hp hp₁ n false) (bitWeight_nonneg hp hp₁ _))
      (mul_le_mul_of_nonneg_left (norm_startLaw_le hp hp₁ n true)
        (bitWeight_nonneg hp hp₁ _))).trans_eq
      (by simp [bitWeight])

end C153.FastDefect
