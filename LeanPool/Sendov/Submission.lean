/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Sendov.Conjecture
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_sendov :
    ∀ {n : ℕ},
      2 ≤ n →
        ∀ {p : Polynomial ℂ},
          p.natDegree = n →
            (∀ w ∈ p.roots, ‖w‖ ≤ 1) →
              ∀ {a : ℂ},
                Polynomial.eval a p = 0 →
                  ∃ (ζ : ℂ),
                    Polynomial.eval ζ
                          ((Polynomial.derivative : Polynomial ℂ → Polynomial ℂ) p) =
                        0 ∧
                      ‖ζ - a‖ ≤ 1 :=
  _root_.Sendov.sendov

public theorem problem_phelps_rodriguez :
    ∀ {n : ℕ},
      2 ≤ n →
        ∀ {p : Polynomial ℂ},
          p.natDegree = n →
            (∀ w ∈ p.roots, ‖w‖ ≤ 1) →
              ∀ {a : ℂ},
                Polynomial.eval a p = 0 →
                  (∃ (ζ : ℂ),
                      Polynomial.eval ζ
                            ((Polynomial.derivative : Polynomial ℂ → Polynomial ℂ) p) =
                          0 ∧
                        ‖ζ - a‖ < 1) ∨
                    ‖a‖ = 1 ∧
                      ∃ (c : ℂ),
                        c ≠ 0 ∧
                          p =
                            HMul.hMul (α := Polynomial ℂ)
                              ((Polynomial.C : ℂ → Polynomial ℂ) c : Polynomial ℂ)
                              (HSub.hSub (β := Polynomial ℂ)
                                (HPow.hPow (α := Polynomial ℂ) Polynomial.X n)
                                ((Polynomial.C : ℂ → Polynomial ℂ) (a ^ n) : Polynomial ℂ)) :=
  _root_.Sendov.phelps_rodriguez
