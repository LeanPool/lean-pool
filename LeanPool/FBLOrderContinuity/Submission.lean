/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FBLOrderContinuity.Extension
public import LeanPool.FBLOrderContinuity.Order
public import LeanPool.FBLOrderContinuity.Parameters
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_intro_infty.{u, v} :
    ∀ {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E]
      [CompleteSpace F] (T : F →L[ℝ] E),
      IsOrderContinuousOp
          (↑(FBLOrderContinuousLH.induced FBLOrderContinuousLH.Exponent.infinity
                  T).toContinuousLinearMap :
            FBLOrderContinuousLH.Free FBLOrderContinuousLH.Exponent.infinity F →ₗ[ℝ]
              FBLOrderContinuousLH.Free FBLOrderContinuousLH.Exponent.infinity E) ↔
        T = 0 ∨ FBLOrderContinuousLH.BoundedBelow.{v, u} (X := F) (Y := E) (⇑T : F → E) :=
  _root_.FBLOrderContinuousLH.intro_infty

public theorem problem_intro_poe.{u, v} :
    ∀ {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E]
      [CompleteSpace F] (p : FBLOrderContinuousLH.Exponent),
      p.IsFinite →
        ∀ (T : F →L[ℝ] E),
          (IsOrderContinuousOp
                (↑(FBLOrderContinuousLH.induced p T).toContinuousLinearMap :
                  FBLOrderContinuousLH.Free p F →ₗ[ℝ] FBLOrderContinuousLH.Free p E) ↔
              T = 0 ∨
                FBLOrderContinuousLH.BoundedBelow.{v, u} (X := F) (Y := E) (⇑T : F → E) ∧
                  FBLOrderContinuousLH.HasPOE p E (↑T : F →ₗ[ℝ] E).range) ∧
            (IsOrderContinuousOp
                (↑(FBLOrderContinuousLH.induced p T).toContinuousLinearMap :
                  FBLOrderContinuousLH.Free p F →ₗ[ℝ] FBLOrderContinuousLH.Free p E) ↔
              (FBLOrderContinuousLH.induced p T).toContinuousLinearMap = 0 ∨
                FBLOrderContinuousLH.IsLatticeEmbedding (FBLOrderContinuousLH.induced p T)) :=
  _root_.FBLOrderContinuousLH.intro_poe

public theorem problem_cross_parameter_inclusion.{u} :
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] (p q : FBLOrderContinuousLH.Exponent) (hpq : p < q),
      (FBLOrderContinuousLH.parameterConditions p q (LT.lt.le hpq) E).TFAE :=
  _root_.FBLOrderContinuousLH.cross_parameter_inclusion
