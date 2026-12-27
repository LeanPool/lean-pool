/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.GaussianFourthMoment.FourthMoment
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open MeasureTheory ProbabilityTheory

public theorem problem_abs_measureReal_le_sub_cdf_le_fourthMoment :
    ∀ {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω},
      IsIsonormalProcess W P → ∀ {q : ℕ}, 1 ≤ q → ∀ {F : Lp ℝ 2 P},
      F ∈ isonormalWienerChaos W P q → ∫ ω, F ω ^ 2 ∂P = 1 →
      ∀ z : ℝ, |P.real {ω | F ω ≤ z} - cdf (gaussianReal 0 1) z| ≤
        Real.sqrt (((q : ℝ) - 1) / (3 * (q : ℝ)) * (∫ ω, F ω ^ 4 ∂P - 3)) :=
  _root_.ProbabilityTheory.abs_measureReal_le_sub_cdf_le_fourthMoment

public theorem problem_wassersteinEDist_one_isonormal_le_fourthMoment :
    ∀ {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω},
      IsIsonormalProcess W P → ∀ {q : ℕ}, 1 ≤ q → ∀ {F : Lp ℝ 2 P},
      F ∈ isonormalWienerChaos W P q → ∫ ω, F ω ^ 2 ∂P = 1 →
      TauCeti.wassersteinEDist 1 (P.map F) (gaussianReal 0 1) ≤
        ENNReal.ofReal (Real.sqrt (2 / Real.pi) *
          Real.sqrt (((q : ℝ) - 1) / (3 * (q : ℝ)) * (∫ ω, F ω ^ 4 ∂P - 3))) :=
  _root_.ProbabilityTheory.wassersteinEDist_one_isonormal_le_fourthMoment

public theorem problem_fourthMoment_steinWeight_variance_le :
    ∀ {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
      (hW : IsIsonormalProcess W P) {q : ℕ}, 1 ≤ q → ∀ {F : Lp ℝ 2 P},
      F ∈ isonormalWienerChaos W P q → ∫ ω, F ω ^ 2 ∂P = 1 →
      MemLp F 4 P ∧
        MemLp (isonormalSteinWeight hW F) 2 P ∧
        ∫ ω, (1 - isonormalSteinWeight hW F ω) ^ 2 ∂P ≤
          ((q : ℝ) - 1) / (3 * (q : ℝ)) * (∫ ω, F ω ^ 4 ∂P - 3) :=
  _root_.ProbabilityTheory.fourthMoment_steinWeight_variance_le

public theorem problem_three_le_integral_pow_four_of_mem_isonormalWienerChaos :
    ∀ {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω},
      IsIsonormalProcess W P → ∀ {q : ℕ}, 2 ≤ q → ∀ {F : Lp ℝ 2 P},
      F ∈ isonormalWienerChaos W P q → ∫ ω, F ω ^ 2 ∂P = 1 →
      3 ≤ ∫ ω, F ω ^ 4 ∂P :=
  _root_.ProbabilityTheory.three_le_integral_pow_four_of_mem_isonormalWienerChaos
