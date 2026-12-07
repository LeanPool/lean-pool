/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.WeightedNormality

/-! Finite expectation under the shared Bernoulli word law. -/

@[expose] public section


namespace Agafonov
open scoped BigOperators
namespace LetterDistribution
variable {b : ℕ}

/-- Recursive product expectation, equivalent to the explicit fixed-length word sum. -/
noncomputable def wordExpect (α : LetterDistribution b) :
    ℕ → (List (Fin b) → ℝ) → ℝ
  | 0, F => F []
  | n + 1, F => ∑ a, α.prob a * α.wordExpect n (fun w => F (a :: w))

@[simp] theorem wordExpect_zero (α : LetterDistribution b) (F : List (Fin b) → ℝ) :
    α.wordExpect 0 F = F [] := rfl

@[simp] theorem wordExpect_succ (α : LetterDistribution b) (n : ℕ)
    (F : List (Fin b) → ℝ) :
    α.wordExpect (n + 1) F = ∑ a, α.prob a * α.wordExpect n (fun w => F (a :: w)) := rfl

theorem wordExpect_congr (α : LetterDistribution b) (n : ℕ)
    {F G : List (Fin b) → ℝ} (h : ∀ w, w.length = n → F w = G w) :
    α.wordExpect n F = α.wordExpect n G := by
  induction n generalizing F G with
  | zero => exact h [] rfl
  | succ n ih =>
    apply Finset.sum_congr rfl
    intro a _
    apply congrArg (α.prob a * ·)
    apply ih
    intro w hw
    exact h (a :: w) (by simp [hw])

@[simp] theorem wordExpect_const (α : LetterDistribution b) (n : ℕ) (c : ℝ) :
    α.wordExpect n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih, ← Finset.sum_mul, α.sum_eq_one]

theorem wordExpect_eq_sum (α : LetterDistribution b) (n : ℕ)
    (F : List (Fin b) → ℝ) :
    α.wordExpect n F = ∑ w : Fin n → Fin b, α.wordMass (List.ofFn w) * F (List.ofFn w) := by
  induction n generalizing F with
  | zero => simp [wordExpect]
  | succ n ih =>
    rw [wordExpect_succ, ← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin b)).sum_comp]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    simp [Fin.consEquiv, List.ofFn_succ, mul_assoc]

theorem wordExpect_add (α : LetterDistribution b) (n : ℕ)
    (F G : List (Fin b) → ℝ) :
    α.wordExpect n (fun w => F w + G w) = α.wordExpect n F + α.wordExpect n G := by
  simp only [wordExpect_eq_sum, mul_add, Finset.sum_add_distrib]

theorem wordExpect_sub (α : LetterDistribution b) (n : ℕ)
    (F G : List (Fin b) → ℝ) :
    α.wordExpect n (fun w => F w - G w) = α.wordExpect n F - α.wordExpect n G := by
  simp only [wordExpect_eq_sum, mul_sub, Finset.sum_sub_distrib]

theorem wordExpect_mul_const (α : LetterDistribution b) (n : ℕ)
    (F : List (Fin b) → ℝ) (c : ℝ) :
    α.wordExpect n (fun w => F w * c) = α.wordExpect n F * c := by
  simp only [wordExpect_eq_sum, ← mul_assoc, ← Finset.sum_mul]

theorem wordExpect_const_mul (α : LetterDistribution b) (n : ℕ)
    (c : ℝ) (F : List (Fin b) → ℝ) :
    α.wordExpect n (fun w => c * F w) = c * α.wordExpect n F := by
  simpa only [mul_comm c] using α.wordExpect_mul_const n F c

theorem wordExpect_mono (α : LetterDistribution b) (n : ℕ)
    {F G : List (Fin b) → ℝ} (h : ∀ w, w.length = n → F w ≤ G w) :
    α.wordExpect n F ≤ α.wordExpect n G := by
  simp only [wordExpect_eq_sum]
  exact Finset.sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left (h _ (by simp)) (α.wordMass_nonneg _)

theorem wordExpect_sq_add_const (α : LetterDistribution b) (n : ℕ)
    (F : List (Fin b) → ℝ) (c : ℝ) :
    α.wordExpect n (fun w => (c + F w) ^ 2) =
      c ^ 2 + 2 * c * α.wordExpect n F + α.wordExpect n (fun w => F w ^ 2) := by
  have heq : (fun w => (c + F w) ^ 2) =
      (fun w => c ^ 2 + (2 * c) * F w + F w ^ 2) := by funext w; ring
  rw [heq, wordExpect_add, wordExpect_add, wordExpect_const, wordExpect_const_mul]

end LetterDistribution
end Agafonov
