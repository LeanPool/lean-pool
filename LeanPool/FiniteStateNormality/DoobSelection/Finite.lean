/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.DoobSelection.Selector
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Non-anticipating selection: the finite Bernoulli bound

This is the finite-cylinder estimate underlying Theorem 3.1 of Huang and Mayordomo,
*Selection and Agafonov's theorem* (December 2026).
The selector state type is arbitrary. In particular it may be the whole input
history, and it is not assumed finite or countable. Letter weights may vanish.
-/
@[expose] public section
noncomputable section
namespace DoobSelection
open scoped BigOperators ENNReal
variable {α : Type*} {Q : Type*}

/-- The product mass of a finite word, allowing zero-probability letters. -/
def wordMass (p : α → ℝ≥0∞) (w : List α) : ℝ≥0∞ := (w.map p).prod

@[simp] theorem wordMass_nil
    (p : α → ℝ≥0∞) : wordMass p [] = 1 := rfl
@[simp] theorem wordMass_cons
    (p : α → ℝ≥0∞) (a : α) (w : List α) :
    wordMass p (a :: w) = p a * wordMass p w := rfl

section FiniteMass
variable [Fintype α]

/-- Integration against `n` independent letters, by an explicit finite tree. -/
def wordExpect (p : α → ℝ≥0∞) : ℕ → (List α → ℝ≥0∞) → ℝ≥0∞
  | 0, f => f []
  | n + 1, f => ∑ a, p a * wordExpect p n (fun w => f (a :: w))

@[simp] theorem wordExpect_zero (p : α → ℝ≥0∞) (f : List α → ℝ≥0∞) :
    wordExpect p 0 f = f [] := rfl
@[simp] theorem wordExpect_succ (p : α → ℝ≥0∞) (n : ℕ)
    (f : List α → ℝ≥0∞) :
    wordExpect p (n + 1) f = ∑ a, p a * wordExpect p n (fun w => f (a :: w)) := rfl

@[simp] theorem wordExpect_const (p : α → ℝ≥0∞) (hp : ∑ a, p a = 1)
    (n : ℕ) (c : ℝ≥0∞) : wordExpect p n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [wordExpect_succ, ih, ← Finset.sum_mul, hp, one_mul]

theorem wordExpect_congr (p : α → ℝ≥0∞) (n : ℕ) {f g : List α → ℝ≥0∞}
    (h : ∀ w, w.length = n → f w = g w) : wordExpect p n f = wordExpect p n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    apply Finset.sum_congr rfl
    intro a _
    apply congrArg (p a * ·)
    exact ih (fun w hw => h (a :: w) (by simp [hw]))

/-- The finite-tree expectation is exactly the sum over all length-`n` words. -/
theorem wordExpect_eq_sum (p : α → ℝ≥0∞) (n : ℕ)
    (f : List α → ℝ≥0∞) :
    wordExpect p n f = ∑ w : Fin n → α, wordMass p (List.ofFn w) * f (List.ofFn w) := by
  induction n generalizing f with
  | zero => simp [wordExpect, wordMass]
  | succ n ih =>
    rw [wordExpect_succ, ← (Fin.consEquiv (fun _ : Fin (n + 1) => α)).sum_comp]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    simp [Fin.consEquiv, mul_assoc]

variable [DecidableEq α]

/-- Probability that the selected output already begins with `v` by horizon `n`. -/
def selectedPrefixMass (p : α → ℝ≥0∞) (M : Selector α Q) (q : Q)
    (n : ℕ) (v : List α) : ℝ≥0∞ :=
  wordExpect p n (fun w => if v.IsPrefix (M.select q w) then 1 else 0)

@[simp] theorem selectedPrefixMass_nil (p : α → ℝ≥0∞) (hp : ∑ a, p a = 1)
    (M : Selector α Q) (q : Q) (n : ℕ) : selectedPrefixMass p M q n [] = 1 := by
  simp [selectedPrefixMass, hp]

/-- Main finite estimate. It uses only non-anticipation and normalization, not
full support, finite state, positive selection density, or eventual selection. -/
theorem selectedPrefixMass_le (p : α → ℝ≥0∞) (hp : ∑ a, p a = 1)
    (M : Selector α Q) (q : Q) (n : ℕ) (v : List α) :
    selectedPrefixMass p M q n v ≤ wordMass p v := by
  induction n generalizing q v with
  | zero =>
    cases v <;> simp [selectedPrefixMass, Selector.select, wordMass]
  | succ n ih =>
    cases v with
    | nil => simp [hp]
    | cons b v =>
      cases hq : M.keep q with
      | false =>
        have hrec : selectedPrefixMass p M q (n + 1) (b :: v) =
            ∑ a, p a * selectedPrefixMass p M (M.step q a) n (b :: v) := by
          simp [selectedPrefixMass, Selector.select, hq]
        rw [hrec]
        calc
          _ ≤ ∑ a, p a * wordMass p (b :: v) := by
            exact Finset.sum_le_sum (fun a _ => mul_le_mul_right (ih (M.step q a) (b :: v)) _)
          _ = wordMass p (b :: v) := by rw [← Finset.sum_mul, hp, one_mul]
      | true =>
        have hrec : selectedPrefixMass p M q (n + 1) (b :: v) =
            p b * selectedPrefixMass p M (M.step q b) n v := by
          simp only [selectedPrefixMass, wordExpect_succ]
          have hterm (a : α) :
              wordExpect p n (fun w => if (b :: v).IsPrefix (M.select q (a :: w))
                then 1 else 0) =
              if a = b then selectedPrefixMass p M (M.step q b) n v else 0 := by
            by_cases hab : a = b
            · subst a; simp [selectedPrefixMass, Selector.select, hq]
            · have hba : b ≠ a := Ne.symm hab
              simp [Selector.select, hq, hba, wordExpect_const, hp, hab]
          simp_rw [hterm]
          simp [selectedPrefixMass]
        rw [hrec, wordMass_cons]
        exact mul_le_mul_right (ih (M.step q b) v) _

end FiniteMass

/-- An arbitrary history predicate is a selector. `keep` is tested before the
current letter is appended, as in Huang and Mayordomo, Section 3.1. -/
def historySelector (τ : List α → Bool) : Selector α (List α) where
  step w a := w ++ [a]
  keep := τ
  start := []

@[simp] theorem historySelector_run
    (τ : List α → Bool) (u v : List α) :
    (historySelector τ).run u v = u ++ v := by
  induction v generalizing u with
  | nil => simp [historySelector]
  | cons a v ih => simpa [Selector.run, historySelector, List.append_assoc] using ih (u ++ [a])

end DoobSelection

end
