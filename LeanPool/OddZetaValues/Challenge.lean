/-
Copyright (c) 2026 OpenAI and the Formal Conjectures Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, The Formal Conjectures Authors
-/
-- Adapted from the upstream comparator statements for Lean Pool.

module

public import LeanPool.OddZetaValues
meta import LeanPoolLinters.Challenge

/-! # Challenges for odd zeta values and the Hoffman basis -/

challenge_pair

open OAI.NumberTheory.Transcendence.MixedTate

public theorem problem_algebraicIndependent_pi_oddZeta :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun
      | (none : Option ℕ) => (Real.pi : ℂ)
      | some n => riemannZeta (2 * n + 3)) :=
  sorry

public theorem problem_hoffman_basis_rat : Hoffman.HoffmanBasisOver ℚ :=
  sorry

public theorem problem_hoffman_basis_alg :
    Hoffman.HoffmanBasisOver (algebraicClosure ℚ ℂ) :=
  sorry

public theorem problem_irrational_seven : ∃ x, Irrational x ∧ riemannZeta 7 = x :=
  sorry

public theorem problem_irrational_nine : ∃ x, Irrational x ∧ riemannZeta 9 = x :=
  sorry

public theorem problem_irrational_eleven : ∃ x, Irrational x ∧ riemannZeta 11 = x :=
  sorry

public theorem problem_irrational_odd :
    ∀ n : ℕ, 0 < n → ∃ x, Irrational x ∧ riemannZeta (2 * n + 1) = x :=
  sorry

public theorem problem_transcendental_three : Transcendental ℚ (riemannZeta 3) :=
  sorry

public theorem problem_zagier_conjecture :
    ∀ n : ℕ, Module.finrank ℚ (ZagierMZV.mzvSpanOfWeight n) = ZagierMZV.zagierDim n :=
  sorry
