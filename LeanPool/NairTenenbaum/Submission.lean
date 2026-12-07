/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.NairTenenbaum.Results.FamilyTheorems
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_theoremOne_for_families :
    ∀ {g : ℕ},
      0 < g →
        ∀ {A B ε δ : ℝ},
          1 ≤ A →
            1 ≤ B →
              0 < ε →
                HPow.hPow (α := ℝ) (↑g : ℝ) 2 * ε ≤ 1 / 8 →
                  0 < δ →
                    δ ≤ 1 →
                      ∃ (c₀ : ℝ),
                        0 < c₀ ∧
                          ∃ (C : ℕ → ℝ),
                            (∀ (D : ℕ), 0 < C D) ∧
                              ∀ (k : ℕ) (Q : Fin k → Polynomial ℤ)
                                (hQ : NairTenenbaum.NoFixedPrimeDivisor (∏ j : Fin k, Q j)),
                                Polynomial.natDegree (R := ℤ) (∏ j : Fin k, Q j) = g →
                                  ∀ (F : NairTenenbaum.ArithmeticMap k),
                                    NairTenenbaum.Admissible A B (ε * δ / 3) F →
                                      ∀ (x y : ℝ),
                                        c₀ *
                                              HPow.hPow (α := ℝ)
                                                (↑(NairTenenbaum.polynomialHeight
                                                      (∏ j : Fin k, Q j)) :
                                                  ℝ)
                                                δ <
                                            x →
                                          x ^ (4 * HPow.hPow (α := ℝ) (↑g : ℝ) 2 * ε) ≤ y →
                                            y ≤ x →
                                              NairTenenbaum.shortSum Q F x y ≤
                                                C
                                                    (NairTenenbaum.familyBadDiscriminant Q
                                                      hQ) *
                                                  NairTenenbaum.familyMainTerm Q hQ F x y :=
  _root_.NairTenenbaum.theoremOne_for_families
