/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153ConvolutionRing

public import LeanPool.ThreeFourStateParity.FourState.C153SlowBernoulli
/-! # Genuine Bernoulli smoothing of the independent slow time-one law -/

@[expose] public section

noncomputable section
open scoped BigOperators lp NNReal

namespace C153.FastDefect

open IntegerSmoothing FastSmoothing SlowParity CXS61Lean3.TV

/-- A binomial count embedded at its ordinary integer displacement, not at
one scaled parity class. -/
theorem ordinary_binomial_atoms (n : ℕ) (p : ℝ) :
    (∑ k ∈ Finset.range (n + 1), binMass n p k • atom (k : ℤ)) = integerBinomial n p := by
  ext x
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    atom_apply, mul_ite, mul_one, mul_zero]
  change (∑ k ∈ Finset.range (n + 1), if x = (k : ℤ) then binMass n p k else 0) =
    onInteger (binMass n p) x
  cases x with
  | ofNat x =>
    change (∑ k ∈ Finset.range (n + 1), if (x : ℤ) = (k : ℤ) then binMass n p k else 0) =
      binMass n p x
    simp only [Int.natCast_inj, Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · symm
      simp [binMass, Nat.choose_eq_zero_of_lt (show n < x by simpa using h)]
  | negSucc x =>
    exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by omega)

theorem halfBernoulliIsMixture : halfBernoulli =
    (1 / 2 : ℝ) • atom 1 + (1 - (1 / 2 : ℝ)) • atom 0 := by
  rw [halfBernoulli, smul_add, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, add_comm]

/-- Independent repetitions of a half-Bernoulli atom yield the genuine
binomial law, with exactly the shift convention in (D.3). -/
theorem halfBernoulli_power (n : ℕ) :
    convPower halfBernoulli n = integerBinomial n (1 / 2) := by
  rw [halfBernoulliIsMixture, convPower_mixture, ← ordinary_binomial_atoms]
  apply Finset.sum_congr rfl
  intro k _
  rw [convPower_atom, convPower_atom, conv_atom_add, mul_zero, mul_one, add_zero]

theorem slow_power_eq (n : ℕ) : oneStepPower n = convPower (slowLaw 1) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [oneStepPower, convPower, ih]

/-- The exact time-one independent slow-law convolution power has the
second-difference bound used in Appendix D.3. -/
theorem slowPower_second_bound (n : ℕ) :
    ‖diff (diff (oneStepPower n))‖ ≤ 8 / (b₀ * ((n : ℝ) + 1)) := by
  rw [slow_power_eq, slow_bern_split, convPower_mixture]
  let G (k : ℕ) := conv (convPower halfBernoulli k) (convPower slowResidual (n - k))
  have hc (k : ℕ) : ‖diff (diff (G k))‖ ≤ secondDiffL1 k (1 / 2) := by
    dsimp only [G]
    rw [halfBernoulli_power, diff_conv_left, diff_conv_left]
    refine (norm_conv_le _ _).trans ?_
    rw [integer_binomial_second_diff_norm]
    exact (mul_le_mul_of_nonneg_left (norm_convPower_le (le_of_eq norm_slowResidual) (n - k))
      (by exact_mod_cast Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _))).trans_eq (mul_one _)
  change ‖diffLinear (diffLinear (∑ k ∈ Finset.range (n + 1), binMass n b₀ k • G k))‖ ≤ _
  simp only [map_sum, map_smul, diffLinear_apply]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg
    (binMass_nonneg _ b₀_pos.le b₀_lt_one.le _)]
  calc
    _ ≤ binExpect n b₀ (fun k ↦ secondDiffL1 k (1 / 2)) := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_left (hc k) (binMass_nonneg _ b₀_pos.le b₀_lt_one.le _)
    _ ≤ Real.sqrt 2 / ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * b₀ * ((n : ℝ) + 1)) :=
      binomial_averaged_secondDiff_bound n (by norm_num) (by norm_num) b₀_pos b₀_lt_one.le
    _ ≤ _ := by
      have hRoot : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_iff]
        norm_num
      have hM : 0 < b₀ * ((n : ℝ) + 1) := mul_pos b₀_pos (by positivity)
      have hS : 0 < (1 / 2 : ℝ) * (1 - 1 / 2) * b₀ * ((n : ℝ) + 1) := by
        have he : (1 / 2 : ℝ) * (1 - 1 / 2) * b₀ * ((n : ℝ) + 1) =
            (b₀ * ((n : ℝ) + 1)) / 4 := by ring
        rw [he]
        positivity
      apply (div_le_div_iff₀ hS hM).mpr
      have hh := mul_le_mul_of_nonneg_right hRoot hM.le
      nlinarith only [hh]

end C153.FastDefect
