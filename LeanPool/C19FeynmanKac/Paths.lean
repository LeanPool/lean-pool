/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19FeynmanKac.Periodic

/-! # Path weights, mass loss, and evaluation of the Poisson series -/

@[expose] public section

open Matrix
open scoped Matrix.Norms.Operator

namespace C19FeynmanKac

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Sum the terminal payoff over paths with exactly n trials. Each extension
multiplies the transition weights, so paths killed at a trial contribute zero. -/
def pathPayoff (P : Matrix X X ℝ) (f : X → ℝ) : ℕ → X → ℝ
  | 0 => f
  | n + 1 => fun x => ∑ y, P x y * pathPayoff P f n y

theorem pathPayoff_eq_power (P : Matrix X X ℝ) (f : X → ℝ) (n : ℕ) :
    pathPayoff P f n = (P ^ n) *ᵥ f := by
  induction n with
  | zero => rw [pathPayoff, pow_zero, Matrix.one_mulVec]
  | succ n ih =>
    rw [pathPayoff, ih, pow_succ']
    exact Matrix.mulVec_mulVec f P (P ^ n)

omit [DecidableEq X] in
theorem pathPayoff_nonneg (P : Matrix X X ℝ) (f : X → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hf : ∀ x, 0 ≤ f x) (n : ℕ) (x : X) :
    0 ≤ pathPayoff P f n x := by
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih => exact Finset.sum_nonneg fun y _ => mul_nonneg (hP x y) (ih y)

omit [DecidableEq X] in
theorem pathPayoff_le_constant (P : Matrix X X ℝ) (f : X → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hs : ∀ x, ∑ y, P x y ≤ 1)
    {c : ℝ} (hc : 0 ≤ c) (hf : ∀ x, f x ≤ c) (n : ℕ) (x : X) :
    pathPayoff P f n x ≤ c := by
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih =>
    calc
      _ ≤ ∑ y, P x y * c := Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (ih y) (hP x y)
      _ ≤ c := by
        rw [← Finset.sum_mul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hs x) hc

omit [DecidableEq X] in
/-- A probability-preserving trial preserves the unit payoff at every length. -/
theorem pathPayoff_one_of_stochastic (P : Matrix X X ℝ)
    (hs : ∀ x, ∑ y, P x y = 1) (n : ℕ) (x : X) :
    pathPayoff P (fun _ => 1) n x = 1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simpa [pathPayoff, ih] using hs x

/-- Every conditional payoff for a bounded nonnegative experiment remains
bounded when the declared potential is a killing rate. -/
theorem periodic_pathPayoff_bounds (L : ℕ) [NeZero L] (V f : Site L → ℝ)
    {rate c : ℝ} (hrate : 0 < rate) (hV0 : ∀ x, 0 ≤ V x)
    (hV : ∀ x, 24 / 19 + V x ≤ rate) (hc : 0 ≤ c)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ c) (n : ℕ) (x : Site L) :
    0 ≤ pathPayoff (transition L V rate) f n x ∧
      pathPayoff (transition L V rate) f n x ≤ c := by
  have hP := transition_nonneg L V hrate hV
  refine ⟨pathPayoff_nonneg _ _ hP (fun x => (hf x).1) n x,
    pathPayoff_le_constant _ _ hP (fun x => ?_) hc (fun x => (hf x).2) n x⟩
  rw [transition_row_sum L V x]
  linarith [div_nonneg (hV0 x) hrate.le]

end
end C19FeynmanKac
