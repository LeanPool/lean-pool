/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.HasseMinkowski.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_hasseMinkowski.{u_1} :
    ∀ {V : Type u_1} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
      (Q : QuadraticForm ℚ V),
      HasseMinkowski.Isotropic Q ↔ HasseMinkowski.EverywhereLocallyIsotropic Q :=
  _root_.HasseMinkowski.hasseMinkowski

public theorem problem_meyer.{u_1} :
    ∀ {V : Type u_1} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
      (Q : QuadraticForm ℚ V),
      5 ≤ Module.finrank ℚ V →
        HasseMinkowski.Indefinite (M := TensorProduct ℚ ℝ V)
            (QuadraticForm.baseChange ℝ Q) →
          HasseMinkowski.Isotropic Q :=
  _root_.HasseMinkowski.meyer
