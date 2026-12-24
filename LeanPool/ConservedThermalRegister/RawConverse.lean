/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.CountableRotors
public import LeanPool.ConservedThermalRegister.U3.Origin

/-! # Raw Converse -/

@[expose] public section

namespace C200.Physical
open Finset U3
open scoped ENNReal
noncomputable section

/-- Tonelli's product identity over a finite array of arbitrary countable alphabets;
the nonnegative extended form never discards mass in the tails. -/
theorem product_tsum {A : Type*} (d : ℕ) (p : Fin d → A → ℝ≥0∞) :
    (∑' x : Fin d → A, ∏ i, p i (x i)) = ∏ i, ∑' a, p i a := by
  induction d with
  | zero => simp [tsum_fintype]
  | succ d ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => A)).tsum_eq _, tsum_prod', Fin.prod_univ_succ]
    simp only [Fin.consEquiv_apply]
    have each (a : A) (x : Fin d → A) : (∏ i, p i (Fin.cons (α := fun _ : Fin (d + 1) => A) a x
      i)) =
        p 0 a * (∏ i, p i.succ (x i)) := by rw [Fin.prod_univ_succ]; simp
    simp only [each, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ih]

/-- Complete untruncated K-row mass in one spatial column. -/
def colMass (w : ℤ → ℝ≥0∞) (K : ℕ) (v : Fin K → ℤ) := ∏ k, w (v k)

/-- Bernoulli edge splitting with *unconditional* two-endpoint weights.
A true bit uses edge mass t(v); the other atom keeps the remaining base mass. -/
def edgeSplit {K : ℕ} (f t : (Fin K → ℤ) → ℝ≥0∞) (v : Fin K → ℤ) (b : Bool) : ℝ≥0∞ :=
  if b then t v else f v - t (v - 1)

/-- Edge feasibility is exactly what makes the lower endpoint the larger atom.
No discreteness of the probabilities or finiteness of the original columns is needed. -/
theorem edgeSplit_le {K : ℕ} (f t : (Fin K → ℤ) → ℝ≥0∞)
    (hf : ∀ v, f v ≠ ∞) (ok : ∀ v, t (v - 1) + t v ≤ f v) (v : Fin K → ℤ) (b : Bool) :
    edgeSplit f t v b ≤ f v - t (v - 1) := by
  cases b
  · rfl
  · change t v ≤ f v - t (v - 1)
    apply ENNReal.le_sub_of_add_le_left _ (ok v)
    exact ne_top_of_le_ne_top (hf v) (le_trans le_self_add (ok v))

/-- Translating one edge endpoint back recovers the original probability of each column. -/
theorem reconstruct_col {K : ℕ} (f t : (Fin K → ℤ) → ℝ≥0∞)
    (ok : ∀ v, t (v - 1) + t v ≤ f v) (v : Fin K → ℤ) :
    f v = ∑ b : Bool, edgeSplit f t (v - fun _ => bit b) b := by
  rw [Fintype.sum_bool]
  have le : t (v - 1) ≤ f v := le_self_add.trans (ok v)
  simpa only [edgeSplit, bit, ite_true, ite_false, Bool.false_eq_true, ← Pi.one_def, ← Pi.zero_def,
    sub_zero] using (add_tsub_cancel_of_le le).symm

/-- Summing the dominant endpoint mass of every column gives one minus total
diagonal matching weight, irrespective of whether the edge optimizer is attained. -/
theorem column_peak_mass {K : ℕ} (f t : (Fin K → ℤ) → ℝ≥0∞)
    (fnorm : ∑' v, f v = 1) (ok : ∀ v, t (v - 1) + t v ≤ f v) :
    (∑' v : Fin K → ℤ, (f v - t (v - 1))) = 1 - (∑' v : Fin K → ℤ, t v) := by
  have le (v : Fin K → ℤ) : t (v - 1) ≤ f v := le_self_add.trans (ok v)
  have each (v : Fin K → ℤ) : (f v - t (v - 1)) + t (v - 1) = f v := tsub_add_cancel_of_le (le v)
  have h := congrArg tsum (funext each)
  change (∑' v, ((f v - t (v - 1)) + t (v - 1))) = ∑' v, f v at h
  rw [fnorm] at h
  rw [tsum_add, show (∑' v, t (v - 1)) = ∑' v, t v from (Equiv.subRight 1).tsum_eq t] at h
  exact ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top h

end
end C200.Physical
