/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SixExponentials.Main
public import LeanPool.SixExponentials.NumberField
public import LeanPool.SixExponentials.Statement
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_six_exponentials_of_numberField :
    ∀ {d l : ℕ},
      d + l < d * l →
        ∀ (x : Fin d → ℂ) (y : Fin l → ℂ),
          LinearIndependent ℚ x →
            LinearIndependent ℚ y →
              ∀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ ↥K],
                ∃ (i : Fin d) (j : Fin l), Complex.exp (x i * y j) ∉ K :=
  _root_.SixExponentials.SX.six_exponentials_of_numberField

public theorem problem_exists_transcendental_exp :
    ∀ {d l : ℕ},
      d + l < d * l →
        ∀ (x : Fin d → ℂ) (y : Fin l → ℂ),
          LinearIndependent ℚ x →
            LinearIndependent ℚ y →
              ∃ (i : Fin d) (j : Fin l), Transcendental ℚ (Complex.exp (x i * y j)) :=
  _root_.SixExponentials.exists_transcendental_exp

public theorem problem_six_exponentials_theorem :
    ∀ (x : Fin 2 → ℂ) (y : Fin 3 → ℂ),
      LinearIndependent ℚ x →
        LinearIndependent ℚ y →
          ∃ (i : Fin 2) (j : Fin 3), Transcendental ℚ (Complex.exp (x i * y j)) :=
  _root_.SixExponentials.six_exponentials_theorem
