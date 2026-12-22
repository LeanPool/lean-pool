/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153FastPoissonKernel
/-! # Fast convolution error via the shared hidden bit, without a spectral expansion -/

@[expose] public section

noncomputable section
open scoped BigOperators lp NNReal

namespace C153.FastDefect

open IntegerSmoothing FastSmoothing SlowParity

private theorem reindex_bool_cubes (F : Bool → Bool → Bool → Mass) :
    (∑ b : Bool, ∑ c : Bool, ∑ d : Bool, F b c d) =
      ∑ d : Bool, ∑ b : Bool, ∑ c : Bool, F b c d := by
  simp only [Fintype.sum_bool]
  abel

/-- The two contiguous stationary blocks share exactly one hidden bit.
Conditional on that bit, the two displacement laws are independent and
reversibility makes both use the fixed-initial-bit law. -/
theorem stationary_block_split (r t : ℝ≥0) {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    poissonReset (r + t) p =
      ∑ d : Bool, bitWeight p d • conv (startAt r p d) (startAt t p d) := by
  calc
    _ = ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
        conv (bitWeight p b • atRate r p b d) (atRate t p d c) := by
      rw [poissonReset_stationary _ hp hp₁]
      simp_rw [startAt_eq_sum (r + t) hp hp₁, atRate_split r t hp hp₁,
        Finset.smul_sum, conv_smul_left]
    _ = ∑ d : Bool, ∑ b : Bool, ∑ c : Bool,
        conv (bitWeight p b • atRate r p b d) (atRate t p d c) :=
      reindex_bool_cubes _
    _ = _ := by
      simp_rw [atRate_reversible r hp hp₁, conv_smul_left, ← Finset.smul_sum,
        ← conv_sum_right, ← conv_sum_left, ← startAt_eq_sum _ hp hp₁]

/-- A single split error is the covariance of the two conditioned endpoint
laws under the shared Bernoulli bit. -/
theorem covariance_split (r t : ℝ≥0) {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    poissonReset (r + t) p - conv (poissonReset r p) (poissonReset t p) =
      (p * (1 - p)) • conv (startAt r p true - startAt r p false)
        (startAt t p true - startAt t p false) := by
  rw [stationary_block_split r t hp hp₁, poissonReset_stationary r hp hp₁,
    poissonReset_stationary t hp hp₁]
  simp only [Fintype.sum_bool, conv_add_left, conv_add_right, conv_sub_left, conv_sub_right,
    conv_smul_left, conv_smul_right, bitWeight, ite_true, Bool.false_eq_true, ite_false]
  module

/-- The single split error has two genuine discrete differences and a unit-norm
convolution factor. This is an exact probabilistic substitute for (D.5)–(D.7). -/
theorem double_difference_split (r t : ℝ≥0) {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    poissonReset (r + t) p - conv (poissonReset r p) (poissonReset t p) =
      (p * (1 - p)) • diff (diff (conv (residualAt r p) (residualAt t p))) := by
  rw [covariance_split r t hp hp₁, conditional_defect_rate r hp hp₁,
    conditional_defect_rate t hp hp₁, diff_conv_left, diff_conv_right]

theorem norm_poissonReset_le (r : ℝ≥0) {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    ‖poissonReset r p‖ ≤ 1 := norm_poissonMix_le r (fun n ↦ norm_atCount_le n hp hp₁)

theorem conv_diff_twice_transfer (f g : Mass) :
    conv f (diff (diff g)) = conv (diff (diff f)) g := by
  rw [← diff_conv_right, ← diff_conv_right, diff_conv_left, diff_conv_left]

/-- One correction for each genuinely shared intermediate bit, propagated by
the actual one-interval law. Index (n) below records (n) such splits. -/
def correction (a : ℝ≥0) (p : ℝ) : ℕ → Mass
  | 0 => 0
  | n + 1 => conv (correction a p n) (poissonReset a p) +
      conv (residualAt (a * ((n + 1 : ℕ) : ℝ≥0)) p) (residualAt a p)

theorem norm_correction_le (a : ℝ≥0) {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    ‖correction a p n‖ ≤ (n : ℝ) := by
  induction n with
  | zero => simp [correction]
  | succ n ih =>
    rw [correction]
    conv_rhs => rw [Nat.cast_succ]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_conv_le _ _).trans ?_
      exact (mul_le_mul ih (norm_poissonReset_le a hp hp₁) (norm_nonneg _)
        (Nat.cast_nonneg n)).trans_eq (mul_one _)
    · refine (norm_conv_le _ _).trans ?_
      exact (mul_le_mul (norm_residualAt_le _ hp hp₁) (norm_residualAt_le _ hp hp₁)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Exact fast-law convolution defect at every integer time, with the
remainder bounded by the number of intermediate bits. -/
theorem fast_defect_exact (a : ℝ≥0) {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    poissonReset (a * ((n + 1 : ℕ) : ℝ≥0)) p - convPower (poissonReset a p) (n + 1) =
      (p * (1 - p)) • diff (diff (correction a p n)) := by
  induction n with
  | zero =>
    have h₀ : diff (0 : Mass) = 0 := diffLinear.map_zero
    simp [correction, convPower, h₀]
  | succ n ih =>
    let r := a * ((n + 1 : ℕ) : ℝ≥0)
    let U := poissonReset a p
    let u := p * (1 - p)
    have hr : a * ((n + 1 + 1 : ℕ) : ℝ≥0) = r + a := by
      dsimp only [r]
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    change poissonReset (a * ((n + 1 + 1 : ℕ) : ℝ≥0)) p - convPower U (n + 1 + 1) = _
    rw [hr, convPower, correction]
    calc
      _ = (poissonReset (r + a) p - conv (poissonReset r p) U) +
          conv (poissonReset r p - convPower U (n + 1)) U := by
        rw [conv_sub_left]
        abel
      _ = u • diff (diff (conv (residualAt r p) (residualAt a p))) +
          u • diff (diff (conv (correction a p n) U)) := by
        rw [double_difference_split r a hp hp₁]
        have hi : poissonReset r p - convPower U (n + 1) =
            u • diff (diff (correction a p n)) := ih
        rw [hi, conv_smul_left]
        simp only [u, diff_conv_left]
      _ = _ := by
        change _ = u • diffLinear (diffLinear
          (conv (correction a p n) U + conv (residualAt r p) (residualAt a p)))
        rw [map_add, map_add, smul_add]
        exact add_comm _ _

/-- Any smoothing law can absorb the two differences. There are just
(n) intervening stationary bits for (n+1) observation intervals. -/
theorem smooth_fast_defect (a : ℝ≥0) {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (n : ℕ) (g : Mass) :
    ‖conv g (poissonReset (a * ((n + 1 : ℕ) : ℝ≥0)) p -
      convPower (poissonReset a p) (n + 1))‖ ≤
      (p * (1 - p)) * ((n : ℝ) * ‖diff (diff g)‖) := by
  rw [fast_defect_exact a hp hp₁, conv_smul_right, conv_diff_twice_transfer, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (sub_nonneg.mpr hp₁))]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp (sub_nonneg.mpr hp₁))
  exact (norm_conv_le _ _).trans ((mul_le_mul_of_nonneg_left
    (norm_correction_le a hp hp₁ n) (norm_nonneg _)).trans_eq (mul_comm _ _))

end C153.FastDefect
