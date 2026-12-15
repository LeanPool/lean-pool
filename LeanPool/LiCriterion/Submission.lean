/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.LiCriterion.Comparator.Solution
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open LiChallenge

public theorem problem_li_criterion :
    Iff RiemannHypothesis
      (∀ (n : Nat),
        @LE.le.{0} Real Real.instLE
          (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
          (Complex.re (LiChallenge.taylorCoeff LiChallenge.riemannXi n))) :=
  _root_.li_criterion

public theorem problem_li_coefficients_eq_zero_sum :
    ∀ (n : ℕ),
    Summable (fun ρ : NontrivialZero =>
        (analyticOrderNatAt riemannXi ρ.val : ℂ) *
          ((1 - (1 - 1 / ρ.val) ^ (-((n : ℤ) + 1)))
            + (1 - (1 - 1 / ρ.val) ^ ((n : ℤ) + 1)))) ∧
    taylorCoeff riemannXi n
      = (2⁻¹ : ℂ) * ∑' ρ : NontrivialZero,
          (analyticOrderNatAt riemannXi ρ.val : ℂ) *
            ((1 - (1 - 1 / ρ.val) ^ (-((n : ℤ) + 1)))
              + (1 - (1 - 1 / ρ.val) ^ ((n : ℤ) + 1))) :=
  _root_.li_coefficients_eq_zero_sum
