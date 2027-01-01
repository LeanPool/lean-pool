/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19FeynmanKac
meta import LeanPoolLinters.Challenge
/-! # C19FeynmanKac challenge pair -/

challenge_pair

open Matrix C19FeynmanKac

/-- A nonzero potential loses exactly one third of the trial mass at each site. -/
public theorem problem_nonzero_killing_control :
    ∀ x : Site 5,
      (∀ y, 0 ≤ transition 5 (fun _ => 1) 3 x y) ∧
        (∑ y, transition 5 (fun _ => 1) 3 x y) = 2 / 3 :=
  C19FeynmanKac.nonzero_killing_control

open MeasureTheory
open scoped Matrix.Norms.Operator

public theorem problem_native_tauUniformized_matrix :
    ∀ (L : ℕ) [NeZero L] (V : Site L → ℝ)
    {rate : ℝ} (_ : rate ≠ 0) (t : ℝ),
      HasSum (fun n : ℕ => (Real.exp (-(rate * t)) * (rate * t)^n / n.factorial) •
      (transition L V rate)^n) (NormedSpace.exp (t • generator L V)) :=
  _root_.C19FeynmanKac.native_tauUniformized_matrix

public theorem problem_native_tauPoisson_integrable :
    ∀ (L : ℕ) [NeZero L] (V f : Site L → ℝ)
    {rate t : ℝ} (hrate : 0 < rate) (ht : 0 ≤ t)
    (_ : ∀ x, 0 ≤ V x) (_ : ∀ x, 24 / 19 + V x ≤ rate) (x : Site L),
      Integrable (fun n => pathPayoff ((generator L V).uniformized rate) f n x)
      (ProbabilityTheory.poissonMeasure ⟨rate * t, mul_nonneg hrate.le ht⟩) :=
  _root_.C19FeynmanKac.native_tauPoisson_integrable

public theorem problem_native_tauPoisson_expectation :
    ∀ (L : ℕ) [NeZero L] (V f : Site L → ℝ)
    {rate t : ℝ} (hrate : 0 < rate) (ht : 0 ≤ t) (x : Site L),
      ((NormedSpace.exp (t • generator L V) *ᵥ f) x) =
      ∫ n, pathPayoff ((generator L V).uniformized rate) f n x
        ∂ProbabilityTheory.poissonMeasure ⟨rate * t, mul_nonneg hrate.le ht⟩ :=
  _root_.C19FeynmanKac.native_tauPoisson_expectation

public theorem problem_tauPoisson_nonzero_killing_expectation :
    ∀ (x : Site 5),
      (∫ n, pathPayoff ((generator 5 (fun _ => 1)).uniformized 3) (fun _ => 1) n x
      ∂ProbabilityTheory.poissonMeasure 3) = Real.exp (-1) :=
  _root_.C19FeynmanKac.tauPoisson_nonzero_killing_expectation
