/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FourExponentials.ExpEOrExpESqTranscendental
public import LeanPool.FourExponentials.FourExponentialsTrdegOne
public import LeanPool.FourExponentials.TwoAlgebraicallyIndependentOfExpColumn
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_four_exponentials_trdeg_one :
    ∀ (l₁₁ l₁₂ l₂₁ l₂₂ : Complex),
      IsAlgebraic Rat (Complex.exp l₁₁) →
        IsAlgebraic Rat (Complex.exp l₁₂) →
          IsAlgebraic Rat (Complex.exp l₂₁) →
            IsAlgebraic Rat (Complex.exp l₂₂) →
              Ne l₁₁ 0 →
                Ne l₁₂ 0 →
                  Ne l₂₁ 0 →
                    Ne l₂₂ 0 →
                      Eq (HMul.hMul l₁₁ l₂₂) (HMul.hMul l₁₂ l₂₁) →
                        LE.le
                            (Algebra.trdeg Rat
                              (Subtype fun (x : Complex) ↦
                                Membership.mem (γ := Subalgebra Rat Complex)
                                  (Algebra.adjoin Rat
                                    (Insert.insert l₁₁
                                      (Insert.insert l₁₂
                                        (Insert.insert l₂₁ (Singleton.singleton l₂₂)))))
                                  x))
                            1 →
                          Or
                            (Exists fun (a : Rat) ↦
                              Exists fun (b : Rat) ↦
                                And (Not (And (Eq a 0) (Eq b 0)))
                                  (And
                                    (Eq
                                      (HAdd.hAdd (HMul.hMul (↑a : Complex) l₁₁)
                                        (HMul.hMul (↑b : Complex) l₂₁))
                                      0)
                                    (Eq
                                      (HAdd.hAdd (HMul.hMul (↑a : Complex) l₁₂)
                                        (HMul.hMul (↑b : Complex) l₂₂))
                                      0)))
                            (Exists fun (a : Rat) ↦
                              Exists fun (b : Rat) ↦
                                And (Not (And (Eq a 0) (Eq b 0)))
                                  (And
                                    (Eq
                                      (HAdd.hAdd (HMul.hMul (↑a : Complex) l₁₁)
                                        (HMul.hMul (↑b : Complex) l₁₂))
                                      0)
                                    (Eq
                                      (HAdd.hAdd (HMul.hMul (↑a : Complex) l₂₁)
                                        (HMul.hMul (↑b : Complex) l₂₂))
                                      0))) :=
  _root_.FourExponentials.four_exponentials_trdeg_one

public theorem problem_exp_e_or_exp_e_sq_transcendental :
    Or (Transcendental Rat (Complex.exp (Complex.exp 1)))
      (Transcendental Rat (Complex.exp (HPow.hPow (Complex.exp 1) 2))) :=
  _root_.FourExponentials.Transcendence.exp_e_or_exp_e_sq_transcendental

public theorem problem_two_algebraically_independent_of_exp_column :
    ∀ (x₁ x₂ y₁ y₂ : Complex),
      LinearIndependent Rat (Matrix.vecCons x₁ (Matrix.vecCons x₂ Matrix.vecEmpty)) →
        LinearIndependent Rat (Matrix.vecCons y₁ (Matrix.vecCons y₂ Matrix.vecEmpty)) →
          IsAlgebraic Rat (Complex.exp (HMul.hMul x₁ y₂)) →
            IsAlgebraic Rat (Complex.exp (HMul.hMul x₂ y₂)) →
              Exists fun (a : Complex) ↦
                And
                  (Membership.mem (γ := Set Complex)
                    (Insert.insert x₁
                      (Insert.insert x₂
                        (Insert.insert y₁
                          (Insert.insert y₂
                            (Insert.insert (Complex.exp (HMul.hMul x₁ y₁))
                              (Insert.insert (Complex.exp (HMul.hMul x₁ y₂))
                                (Insert.insert (Complex.exp (HMul.hMul x₂ y₁))
                                  (Singleton.singleton
                                    (Complex.exp (HMul.hMul x₂ y₂))))))))))
                    a)
                  (Exists fun (b : Complex) ↦
                    And
                      (Membership.mem (γ := Set Complex)
                        (Insert.insert x₁
                          (Insert.insert x₂
                            (Insert.insert y₁
                              (Insert.insert y₂
                                (Insert.insert (Complex.exp (HMul.hMul x₁ y₁))
                                  (Insert.insert (Complex.exp (HMul.hMul x₁ y₂))
                                    (Insert.insert (Complex.exp (HMul.hMul x₂ y₁))
                                      (Singleton.singleton
                                        (Complex.exp (HMul.hMul x₂ y₂))))))))))
                        b)
                      (AlgebraicIndependent Rat
                        (Matrix.vecCons a (Matrix.vecCons b Matrix.vecEmpty)))) :=
  _root_.FourExponentials.two_algebraically_independent_of_exp_column
