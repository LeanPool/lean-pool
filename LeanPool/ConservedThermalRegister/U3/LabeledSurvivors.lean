/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.U3.RateLedger

/-! # U3 Labeled Survivors -/

@[expose] public section
namespace U3
open Finset
noncomputable section
/-- Count the true entries in an ordered mask of report labels. -/
def kept : List Bool → ℕ
  | [] => 0
  | true :: m => kept m + 1
  | false :: m => kept m
/-- Keep the reports at true mask entries and preserve their original order. -/
def selectSurvivors {A : Type*} : (m : List Bool) → (Fin m.length → A) → (Fin (kept m) → A)
  | [], y => y
  | true :: m, y => Fin.cons (y 0) (selectSurvivors m (Fin.tail y))
  | false :: m, y => selectSurvivors m (Fin.tail y)
variable {d : ℕ}

/-- Projection of an actual intact report vector at fixed origin, not a newly drawn write. -/
theorem survivor_test (p : G d → ℝ) (hn : ∑ z, p z = 1) (θ : G d) (m : List Bool)
    (f : (Fin (kept m) → G d) → ℝ) :
    (∑ y, like p θ y * f (selectSurvivors m y)) = ∑ v, like p θ v * f v := by
  induction m with
  | nil => rfl
  | cons b m ih =>
    cases b
    · refine (sum_report_cons (fun y : Fin (m.length + 1) → G d => like p θ y * f (selectSurvivors
      (false :: m) y))).trans ?_
      simp only [selectSurvivors, Fin.tail_cons, like_cons, mul_assoc, ← mul_sum]
      rw [← sum_mul, shift_sum, hn, one_mul]; exact ih _
    · refine (sum_report_cons (fun y : Fin (m.length + 1) → G d => like p θ y * f (selectSurvivors
      (true :: m) y))).trans ?_
      change _ = ∑ v : Fin (kept m + 1) → G d, like p θ v * f v
      rw [sum_report_cons (fun v : Fin (kept m + 1) → G d => like p θ v * f v)]
      apply sum_congr rfl; intro a _
      simp only [selectSurvivors, Fin.tail_cons, Fin.cons_zero, like_cons, mul_assoc, ← mul_sum]
      rw [ih (fun v => f (Fin.cons a v))]; rfl

theorem survivor_written_test (p : G d → ℝ) (hn : ∑ z, p z = 1) (g : G d) (m : List Bool)
    (f : (Fin (kept m) → G d) → ℝ) :
    (∑ y, writtenMass p g y * f (selectSurvivors m y)) = ∑ v, writtenMass p g v * f v := by
  unfold writtenMass
  simp only [mul_assoc, ← mul_sum, sum_mul]
  congr 1
  rw [sum_comm, (sum_comm (f := fun v z => p z * (like p (g + z) v * f v)))]
  apply sum_congr rfl; intro z _
  simp only [← mul_sum, survivor_test p hn]

end
end U3
