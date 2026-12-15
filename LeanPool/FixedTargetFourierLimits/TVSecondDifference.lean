/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.TVScoreMoments

/-! The exact second-difference score and quantitative binomial L1 smoothing. -/

@[expose] public section

noncomputable section
open scoped BigOperators
namespace CXS61Lean3.TV

/-- Backward shift of a nonnegative-lattice mass; negative positions have zero mass. -/
def backShift (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => f j

@[simp] theorem backShift_zero (f : ℕ → ℝ) : backShift f 0 = 0 := rfl
@[simp] theorem backShift_succ (f : ℕ → ℝ) (j : ℕ) : backShift f (j+1) = f j := rfl

/-- Exact adjacent-rank binomial identity on the left edge, including zero masses. -/
theorem binMass_raise_left (n j : ℕ) (p : ℝ) :
    (n+1 : ℝ)*(1-p)*binMass n p j = (n+1-j : ℝ)*binMass (n+1) p j := by
  by_cases hj : j ≤ n
  · have hc := Nat.choose_mul_succ_eq n j
    have hc' : (n.choose j : ℝ)*(n+1) = ((n+1).choose j : ℝ)*(n+1-j) := by
      have h := congrArg (fun t : ℕ => (t : ℝ)) hc
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Nat.cast_sub (by omega : j ≤ n+1)] using h
    have he : n+1-j = n-j+1 := by omega
    unfold binMass
    rw [he, pow_succ]
    nlinarith [congrArg (fun x : ℝ => x * p^j * (1-p)^(n-j) * (1-p)) hc']
  · have hn : n < j := by omega
    by_cases he : j = n+1
    · subst j
      simp [binMass]
    · have hn' : n+1 < j := by omega
      simp [binMass, Nat.choose_eq_zero_of_lt hn, Nat.choose_eq_zero_of_lt hn']

/-- Exact adjacent-rank binomial identity for a translated mass. -/
theorem binMass_raise_right (n j : ℕ) (p : ℝ) :
    (n+1 : ℝ)*p*backShift (binMass n p) j = (j : ℝ)*binMass (n+1) p j := by
  cases j with
  | zero => simp
  | succ j =>
    have hc : (n+1 : ℝ) * (n.choose j : ℝ) =
        ((n+1).choose (j+1) : ℝ) * (j+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n j
    simp only [backShift_succ, binMass, Nat.cast_add,
      Nat.cast_one, Nat.add_sub_add_right, pow_succ]
    nlinarith [congrArg (fun x : ℝ => x * p^j * (1-p)^(n-j) * p) hc]

/-- The actual second finite difference, with the boundary convention explicit. -/
def secondDiff (n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  binMass n p j - 2*backShift (binMass n p) j + backShift (backShift (binMass n p)) j

/-- First-difference score obtained from adjacent actual binomial masses. -/
theorem binMass_first_score (n j : ℕ) (p : ℝ) :
    (n+1 : ℝ)*(p*(1-p))*(binMass n p j-backShift (binMass n p) j) =
      ((n+1 : ℝ)*p-j)*binMass (n+1) p j := by
  linear_combination p * binMass_raise_left n j p - (1-p) * binMass_raise_right n j p

private theorem binMass_first_score_shift (n j : ℕ) (p : ℝ) :
    (n+1 : ℝ)*(p*(1-p))*(backShift (binMass n p) j-backShift (backShift (binMass n p)) j) =
      ((n+1 : ℝ)*p-j+1)*backShift (binMass (n+1) p) j := by
  cases j with
  | zero => simp
  | succ j =>
    simpa [Nat.cast_add, Nat.cast_one, sub_add, add_sub_assoc] using binMass_first_score n j p

/-- DRE22 equation (3) without division; valid even at p=0 and p=1. -/
theorem binMass_second_score_identity (n j : ℕ) (p : ℝ) :
    (n+2 : ℝ)*(n+1)*(p*(1-p))^2 * secondDiff n p j =
      binMass (n+2) p j * secondScore (n+2) p j := by
  have h1 := binMass_first_score n j p
  have h2 := binMass_first_score_shift n j p
  have h3 := binMass_first_score (n+1) j p
  have h4 := binMass_raise_right (n+1) j p
  simp only [Nat.cast_add, Nat.cast_one] at h3 h4
  unfold secondDiff secondScore
  push_cast
  linear_combination
    (n+2 : ℝ)*(p*(1-p))*h1 - (n+2 : ℝ)*(p*(1-p))*h2 +
    ((n+1 : ℝ)*p-j)*h3 - (1-p)*h4

/-- The complete L1 norm of the actual second difference; its support is 0,...,n+2. -/
def secondDiffL1 (n : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+3), |secondDiff n p j|

theorem secondDiffL1_nonneg (n : ℕ) (p : ℝ) : 0 ≤ secondDiffL1 n p := by
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- There are no omitted tail terms in `secondDiffL1`. -/
theorem secondDiff_eq_zero_above (n j : ℕ) (p : ℝ) (hj : n + 2 < j) :
    secondDiff n p j = 0 := by
  obtain ⟨j, rfl⟩ : ∃ k, j = k+2 := ⟨j-2, by omega⟩
  have h0 : n < j := by omega
  have h1 : n < j+1 := by omega
  have h2 : n < j+2 := by omega
  simp [secondDiff, backShift, binMass, Nat.choose_eq_zero_of_lt h0,
    Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2]

/-- Exact L1/score expectation identification, with positivity coming from the PMF. -/
theorem secondDiffL1_score (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (n+2 : ℝ)*(n+1)*(p*(1-p))^2 * secondDiffL1 n p =
      binExpect (n+2) p (fun j => |secondScore (n+2) p j|) := by
  unfold secondDiffL1 binExpect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have h := congrArg abs (binMass_second_score_identity n j p)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n+2 : ℝ)*(n+1)*(p*(1-p))^2),
    abs_mul, abs_of_nonneg (binMass_nonneg (n+2) hp hp1 j)] at h
  exact h

/-- A genuine all-n binomial smoothing bound in squared form. -/
theorem secondDiffL1_sq_bound (n : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    (secondDiffL1 n p)^2 ≤ 2 / ((n+2 : ℝ)*(n+1)*(p*(1-p))^2) := by
  let D : ℝ := (n+2 : ℝ)*(n+1)*(p*(1-p))^2
  have hD : 0 < D := by dsimp [D]; positivity
  have h := secondScore_abs_expectation_sq (n+2) hp.le hp1.le
  rw [← secondDiffL1_score n hp.le hp1.le] at h
  have hs : (D * secondDiffL1 n p)^2 ≤ 2*D := by
    dsimp [D]
    convert h using 1
    push_cast
    ring
  apply (le_div_iff₀ hD).2
  apply (mul_le_mul_iff_left₀ hD).mp
  nlinarith [hs]

/-- DRE22 equation (4), the uniform inverse-count form of binomial smoothing. -/
theorem secondDiffL1_bound (n : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    secondDiffL1 n p ≤ Real.sqrt 2 / ((n+1 : ℝ)*p*(1-p)) := by
  let d : ℝ := p*(1-p)
  let A : ℝ := (n+1 : ℝ)*d
  let D : ℝ := (n+2 : ℝ)*(n+1)*d^2
  have hd : 0 < d := by dsimp [d]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hDa : A^2 ≤ D := by
    dsimp [A, D]
    nlinarith [sq_nonneg d, (show (0 : ℝ) ≤ n by positivity)]
  have hb : (secondDiffL1 n p)^2 * D ≤ 2 :=
    (le_div_iff₀ hD).1 (secondDiffL1_sq_bound n hp hp1)
  have hm := mul_le_mul_of_nonneg_left hDa (sq_nonneg (secondDiffL1 n p))
  have hs : (A * secondDiffL1 n p)^2 ≤ 2 := by nlinarith
  have hr := Real.le_sqrt_of_sq_le hs
  apply (le_div_iff₀ (by positivity : 0 < (n+1 : ℝ)*p*(1-p))).2
  simpa [A, d, mul_assoc, mul_comm, mul_left_comm] using hr

/-- Averaging over the actual random eligible-center count, using equation (5). -/
theorem binomial_averaged_secondDiff_bound (m : ℕ) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hq1 : q ≤ 1) :
    binExpect m q (fun k => secondDiffL1 k p) ≤
      Real.sqrt 2 / (p*(1-p)*q*(m+1)) := by
  have hd : 0 < p*(1-p) := by positivity
  calc
    binExpect m q (fun k => secondDiffL1 k p) ≤
        ∑ k ∈ Finset.range (m+1), binMass m q k *
          (Real.sqrt 2 / ((k+1 : ℝ)*p*(1-p))) := by
      exact Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (secondDiffL1_bound k hp hp1) (binMass_nonneg m hq.le hq1 k)
    _ = (Real.sqrt 2 / (p*(1-p))) *
        (∑ k ∈ Finset.range (m+1), binMass m q k / (k+1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ (Real.sqrt 2 / (p*(1-p))) * (1/(q*(m+1))) := by
      exact mul_le_mul_of_nonneg_left (binomial_inverse_count_le m hq hq1) (by positivity)
    _ = Real.sqrt 2 / (p*(1-p)*q*(m+1)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

end CXS61Lean3.TV
