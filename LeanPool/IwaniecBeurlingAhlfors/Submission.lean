/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.IwaniecBeurlingAhlfors.Agazzi.Corollary2.Norm
public import LeanPool.IwaniecBeurlingAhlfors.Agazzi.Theorem1
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_theorem1 :
    ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) {φ : (Fin 2 → ℝ) → Fin 2 → ℝ},
      ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) φ →
        Agazzi.IsPeriodic φ →
          0 ≤
            @MeasureTheory.integral _ _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace
              (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume
                Agazzi.unitSquare)
              fun (x : Fin 2 → ℝ) ↦
              Agazzi.integrandL (A + Agazzi.jacobian φ x) - Agazzi.integrandL A :=
  _root_.Agazzi.theorem1

public theorem problem_corollary2_norm :
    ∀ {p : ℝ}, 1 < p → Agazzi.beurlingNorm p = ENNReal.ofReal (Agazzi.pStar p - 1) :=
  _root_.Agazzi.corollary2_norm
