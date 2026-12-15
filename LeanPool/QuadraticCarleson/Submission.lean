/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.QuadraticCarleson.Solution
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_full_LlogL_endpoint :
    ∃ K < ⊤,
      ∀ (f : QuadraticCarleson.L0Infinity),
        (∀ᵐ (x : ℝ),
            ∀ (lam : ℝ),
              QuadraticCarleson.StatementSurface.HasQuadraticPrincipalValue lam f.toFun x
                (QuadraticCarleson.StatementSurface.principalValueRepresentative lam f x)) ∧
          ∀ (α : ℝ),
            0 < α →
              (MeasureTheory.MeasureSpace.volume : Set ℝ → ENNReal)
                  {x : ℝ |
                    ENNReal.ofReal α <
                      QuadraticCarleson.StatementSurface.fullPrincipalValueMaximal f x} ≤
                K *
                  ∫⁻ (x : ℝ),
                    ENNReal.ofReal
                      (‖f.toFun x‖ / α *
                        QuadraticCarleson.StatementSurface.paperLog 1 (‖f.toFun x‖ / α)) :=
  _root_.QuadraticCarleson.StatementSurface.PaperTheorems.full_LlogL_endpoint
