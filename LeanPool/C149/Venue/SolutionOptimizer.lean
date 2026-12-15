/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import LeanPool.C149.C149ActualMaxMinOrder

/-! Simultaneous optimizers, comparison effects and the prescribed-spectrum dual bounds. -/

@[expose] public section

noncomputable section
open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder BigOperators

namespace C149Pilot.Optimizer

open C149.DRE43ThresholdSupport C149.GeneralRateProfile C149.ComparisonEffects
open C149.GeneralRateOperators C149.AlmostProjectiveEffect C149.ActualMaxMinOrder

variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

/-- One concrete maximizing tuple simultaneously has the rate reduction, the
almost-projective comparison/rank reduction, and an attained inner scalar
minimum whose explicit positive-part expression equals the full source profile. -/
theorem exists_simultaneous_optimizer_and_dual
    (tau : Matrix H H ℂ) (c alpha beta xi : ℝ) (htau : tau.PosDef)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ alpha) (hab : alpha ≤ beta) (hxi : 0 ≤ xi) :
    ∃ (C : Matrix H H ℂ) (F0 F1 : Matrix.unitaryGroup H ℂ)
      (g0 g1 : H → ℝ) (tstar : ℝ) (lambda : ℝ),
      Feasible tau alpha beta xi C F0 F1 g0 g1 ∧
      profile tau c alpha beta xi=physicalRateOutput C (tau-C) c beta F0 F1 g0 g1 ∧
      (∀i, g0 i=0 ∨ g0 i=alpha ∨ g0 i=beta ∨ g0 i=tstar) ∧
      (∀i, g1 i=0 ∨ g1 i=alpha ∨ g1 i=beta ∨ g1 i=tstar) ∧
      C.rank+(tau-C).rank≤Fintype.card H+1 ∧
      (∃ E : Matrix H H ℂ, Effect E ∧ AlmostProjective E ∧ C=sandwich tau E) ∧
      nativeFixedValue tau c beta xi F0 F1 g0 g1=profile tau c alpha beta xi ∧
      lambda∈Icc 0 1 ∧
      dualObjective tau (rateMatrix F0 g0) (rateMatrix F1 g1)
        (B0 c beta F0 F1 g0 g1) (B1 c beta F0 F1 g0 g1) xi lambda=
          profile tau c alpha beta xi ∧
      (∀mu∈Icc 0 1, profile tau c alpha beta xi≤
        dualObjective tau (rateMatrix F0 g0) (rateMatrix F1 g1)
          (B0 c beta F0 F1 g0 g1) (B1 c beta F0 F1 g0 g1) xi mu) := by
  exact C149.ActualMaxMinOrder.exists_simultaneous_optimizer_and_dual
    tau c alpha beta xi htau hc hc1 ha hab hxi

/-- Appendix D's full actual order: the source profile is the maximum of the
attained inner positive-part minima over all compatible crossed-cap generators.
This statement includes xi=0 and uses no assumed duality or optimizer witness. -/
theorem profile_isGreatest_nestedDualValues
    (tau : Matrix H H ℂ) (c alpha beta xi : ℝ) (htau : tau.PosDef)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ alpha) (hab : alpha ≤ beta) (hxi : 0 ≤ xi) :
    IsGreatest (nestedDualValues tau c alpha beta xi) (profile tau c alpha beta xi) := by
  exact C149.ActualMaxMinOrder.profile_isGreatest_nestedDualValues
    tau c alpha beta xi htau hc hc1 ha hab hxi

omit [Nonempty H] in
/-- Every admissible generator has an attained scalar minimum equal to its native fixed optimum. -/
theorem nativeFixedValue_isLeast_dual
    (tau : Matrix H H ℂ) (c alpha beta xi : ℝ) (htau : tau.PosDef)
    (hc : 0 ≤ c) (hc1 : c < 1) (hb : 0 ≤ beta) (hab : alpha ≤ beta) (hxi : 0 ≤ xi)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ)
    (hG : AdmissibleGenerators tau alpha beta F0 F1 g0 g1) :
    IsLeast ((dualObjective tau (rateMatrix F0 g0) (rateMatrix F1 g1)
      (B0 c beta F0 F1 g0 g1) (B1 c beta F0 F1 g0 g1) xi) '' Icc 0 1)
      (nativeFixedValue tau c beta xi F0 F1 g0 g1) := by
  exact C149.ActualMaxMinOrder.nativeFixedValue_isLeast_dual
    tau c alpha beta xi htau hc hc1 hb hab hxi F0 F1 g0 g1 hG

end C149Pilot.Optimizer

namespace C149PortBinding

section
open Matrix C003B.BlockGap C149.ComparisonEffects
open scoped MatrixOrder ComplexOrder CStarAlgebra
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

omit [Nonempty H] in
/-- Literal definition binding for `C149.ComparisonEffects.dualObjective`. -/
theorem fixed_generator_dual (tau G0 G1 B0 B1 : Matrix H H ℂ) (xi lambda : ℝ) :
    C149.ComparisonEffects.dualObjective tau G0 G1 B0 B1 xi lambda = (
    rTr (tau*B1)+lambda*(xi-rTr (tau*G1))+rTr (M tau B0 B1-lambda • N tau G0 G1)⁺) := by
  rfl
end

section
open Matrix C003B.BlockGap C149.ComparisonEffects
open scoped MatrixOrder ComplexOrder CStarAlgebra
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

omit [Nonempty H] in
/-- Literal definition binding for `C149.ComparisonEffects.sandwich`. -/
theorem effect_sandwich (tau E : Matrix H H ℂ) :
    C149.ComparisonEffects.sandwich tau E = (
    CFC.sqrt tau * E * CFC.sqrt tau) := by
  rfl
end

end C149PortBinding
