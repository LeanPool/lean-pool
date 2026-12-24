/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153Eq20
/-! # The exact stationary preparation for the four-state upper-bound witness -/

@[expose] public section

noncomputable section
open scoped BigOperators Matrix.Norms.Operator NNReal Kronecker

namespace C153.FastDefect

open FastSmoothing SlowParity

/-- The uniform slow bit times the stationary biased fast bit, exactly
in the row and column order of (22). -/
def jointPreparation (s : ℝ≥0) (i : Bool × Bool) : ℝ :=
  bitWeight (1 / 2) i.1 * bitWeight (familyP s) i.2

theorem jointPreparation_total (s : ℝ≥0) :
    (∑ i : Bool × Bool, jointPreparation s i) = 1 := by
  unfold jointPreparation
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, bitWeight_total, mul_one]

theorem jointPreparation_pos {s : ℝ≥0} (hs : 0 < s) (i : Bool × Bool) :
    0 < jointPreparation s i := by
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have h₁ : 0 < familyP s := by rw [familyP_eq hs]; positivity
  have h₂ : familyP s < 1 := by
    rw [familyP_eq hs]
    exact (div_lt_one (by positivity)).mpr (lt_add_of_pos_right 1 (by positivity))
  have hh : 0 < bitWeight (1 / 2) i.1 := by cases i.1 <;> norm_num [bitWeight]
  have hL : 0 < bitWeight (familyP s) i.2 := by
    cases i.2
    · simpa [bitWeight] using sub_pos.mpr h₂
    · simpa [bitWeight] using h₁
  exact mul_pos hh hL

private theorem stationary_balance {s : ℝ≥0} (hs : 0 < s) :
    ((s : ℝ) : ℂ) * (1 - (familyP s : ℂ)) =
      ((↑(s ^ 3 : ℝ≥0) : ℝ) : ℂ) * (familyP s : ℂ) := by
  push_cast
  have hR : (s : ℝ) * (1 - familyP s) = (s : ℝ) ^ 3 * familyP s := by
    rw [familyP_eq hs]
    have hden : 1 + (s : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp; ring
  exact_mod_cast hR

/-- Without tilting the marks (z=1), the printed preparation is stationary
for the actual four-state generator. -/
theorem fourStateGenerator_stationary {s : ℝ≥0} (hs : 0 < s) :
    (fourStateGenerator s 1).mulVec (fun i ↦ (jointPreparation s i : ℂ)) = 0 := by
  have hbal := stationary_balance hs
  push_cast at hbal
  ext i
  rcases i with ⟨i, j⟩
  cases i <;> cases j <;> simp only [Pi.zero_apply] <;>
    simp [fourStateGenerator, jointPreparation, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      slowGenerator, fastGenerator, bitWeight, Complex.ofReal_sub, add_mul] <;>
    ring_nf <;> first | linear_combination (-hbal / 2) | linear_combination (hbal / 2)

end C153.FastDefect
