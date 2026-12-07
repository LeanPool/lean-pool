/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic

/-! Exact finite-binomial probability identities behind DRE22 positive smoothing. -/

@[expose] public section

noncomputable section
open scoped BigOperators
namespace CXS61Lean3.TV

/-- Actual binomial mass, extended by zero outside `0,...,n`. -/
def binMass (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n-k)

theorem binMass_nonneg (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    0 ≤ binMass n p k := by
  unfold binMass
  positivity

theorem binMass_sum (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n+1), binMass n p k = 1 := by
  have h := add_pow p (1-p) n
  have hs : p + (1-p) = 1 := by ring
  rw [hs, one_pow] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro k hk
  unfold binMass
  ring

/-- Genuine finite binomial PMF; normalization is proved from the binomial theorem. -/
def binomialPMF (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Fin (n+1)) :=
  PMF.ofFintype (fun k => ENNReal.ofReal (binMass n p k)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun (k : Fin (n+1)) _ => binMass_nonneg n hp hp1 k)]
    rw [Fin.sum_univ_eq_sum_range]
    rw [binMass_sum]
    simp)

theorem binomialPMF_mass (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (k : Fin (n + 1)) : (binomialPMF n p hp hp1 k).toReal = binMass n p k := by
  simp [binomialPMF, ENNReal.toReal_ofReal, binMass_nonneg n hp hp1 k]

private theorem reciprocal_mass_step (n k : ℕ) (p : ℝ) :
    p * (n+1 : ℝ) * (binMass n p k / (k+1)) = binMass (n+1) p (k+1) := by
  have hc : (n+1 : ℝ) * (n.choose k : ℝ) =
      ((n+1).choose (k+1) : ℝ) * (k+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  have hk : (k+1 : ℝ) ≠ 0 := by positivity
  unfold binMass
  rw [Nat.add_sub_add_right, pow_succ]
  field_simp
  nlinarith [congrArg (fun x : ℝ => x * p ^ k * (1-p)^(n-k) * p) hc]

/-- Exact inverse-count expectation, including the zero-probability endpoint in multiplied form. -/
theorem binomial_inverse_count_identity (n : ℕ) (p : ℝ) :
    p * (n+1 : ℝ) * (∑ k ∈ Finset.range (n+1), binMass n p k / (k+1)) =
      1 - (1-p)^(n+1) := by
  rw [Finset.mul_sum]
  simp_rw [reciprocal_mass_step]
  have h := binMass_sum (n+1) p
  rw [Finset.sum_range_succ'] at h
  simpa [binMass] using (eq_sub_of_add_eq h)

/-- DRE22 equation (5), as an exact finite probability sum. -/
theorem binomial_inverse_count (n : ℕ) {p : ℝ} (hp : 0 < p) :
    (∑ k ∈ Finset.range (n+1), binMass n p k / (k+1)) =
      (1 - (1-p)^(n+1)) / (p * (n+1)) := by
  apply (eq_div_iff (by positivity : p * (n+1 : ℝ) ≠ 0)).2
  nlinarith [binomial_inverse_count_identity n p]

/-- The all-count reciprocal bound is derived from the actual finite distribution. -/
theorem binomial_inverse_count_le (n : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (∑ k ∈ Finset.range (n+1), binMass n p k / (k+1)) ≤
      1 / (p * (n+1)) := by
  rw [binomial_inverse_count n hp]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : 0 ≤ (1-p)^(n+1) := pow_nonneg (by linarith) _
  linarith

end CXS61Lean3.TV
