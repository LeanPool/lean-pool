/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Bruck.GlobalGrowth
public import LeanPool.Bruck.Main
public import LeanPool.Bruck.StatementChecks
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_bruck_conjecture :
    ∀ {f : ℂ → ℂ},
      Differentiable ℂ f →
        (¬∀ (z : ℂ), f z = f 0) →
          ∀ (a : ℂ),
            Bruck.SharesCM f (deriv f) a →
              Bruck.hyperOrder f < ⊤ →
                (∀ (n : ℕ), 0 < n → Bruck.hyperOrder f ≠ (↑n : ENNReal)) →
                  ∃ (c : ℂ), c ≠ 0 ∧ ∀ (z : ℂ), deriv f z - a = c * (f z - a) :=
  _root_.Bruck.bruck_conjecture

public theorem problem_exists_uniform_maximumModulus_lower_bound :
    ∀ {h : ℂ → ℂ},
      Differentiable ℂ h →
        (¬∀ (z : ℂ), h z = h 0) →
          ∀ (bound : ℝ),
            ∃ (r : ℝ),
              bound ≤ r ∧
                1 ≤ r ∧
                  ∀ (y : ℂ → ℂ),
                    Differentiable ℂ y →
                      (∀ (z : ℂ), deriv y z = Complex.exp (h z) * y z + 1) →
                        Real.exp (Real.exp (Bruck.wvMaximumModulus h r / 2200)) ≤
                          Bruck.wvMaximumModulus y (2 * r) :=
  _root_.Bruck.exists_uniform_maximumModulus_lower_bound

public theorem problem_hyperOrder_eq_limsup_circleAverage_posLog :
    ∀ {f : ℂ → ℂ},
      Differentiable ℂ f →
        (¬∀ (z : ℂ), f z = f 0) →
          Bruck.hyperOrder f =
            Filter.limsup
              (fun (r : ℝ) ↦
                ENNReal.ofReal
                  ((Real.posLog
                        (Real.circleAverage (fun (z : ℂ) ↦ ‖f z‖.posLog) 0 r)).posLog /
                    Real.log r))
              Filter.atTop :=
  _root_.Bruck.hyperOrder_eq_limsup_circleAverage_posLog
