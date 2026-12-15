/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ExpAlpha.ThmA5b
public import LeanPool.ExpAlpha.ThmB1
public import LeanPool.ExpAlpha.ThmB2
public import LeanPool.ExpAlpha.ThmB3
public import LeanPool.ExpAlpha.ThmB4
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_theoremA :
    ∀ (α : ℝ),
      IsIntegral ℚ α →
        α ≠ 0 →
          ∀ (ε : ℝ),
            0 < ε →
              ∃ (c : ℝ),
                0 < c ∧
                  ∀ (p : ℤ) (q : ℕ),
                    0 < q →
                      c /
                          HPow.hPow (α := ℝ) (↑q : ℝ)
                            ((↑(Polynomial.natDegree (minpoly ℚ α) * ExpAlpha.nA α) : ℝ) + ε) ≤
                        |Real.exp α - HDiv.hDiv (α := ℝ) (↑p : ℝ) (↑q : ℝ)| :=
  _root_.ExpAlpha.theoremA

public theorem problem_theoremA_cor :
    ∀ (α : ℝ),
      IsIntegral ℚ α →
        α ≠ 0 →
          ∀ (ε : ℝ),
            0 < ε →
              ∃ (c : ℝ),
                0 < c ∧
                  ∀ (p : ℤ) (q : ℕ),
                    0 < q →
                      c /
                          HPow.hPow (α := ℝ) (↑q : ℝ)
                            ((↑(Polynomial.natDegree (minpoly ℚ α) *
                                    (Polynomial.natDegree (minpoly ℚ α) + 1)) :
                                ℝ) +
                              ε) ≤
                        |Real.exp α - HDiv.hDiv (α := ℝ) (↑p : ℝ) (↑q : ℝ)| :=
  _root_.ExpAlpha.theoremA_cor

public theorem problem_theoremA_trace_zero :
    ∀ (α : ℝ),
      IsIntegral ℚ α →
        α ≠ 0 →
          Polynomial.nextCoeff (minpoly ℚ α) = 0 →
            ∀ (ε : ℝ),
              0 < ε →
                ∃ (c : ℝ),
                  0 < c ∧
                    ∀ (p : ℤ) (q : ℕ),
                      0 < q →
                        c /
                            HPow.hPow (α := ℝ) (↑q : ℝ)
                              ((↑(Polynomial.natDegree (minpoly ℚ α) *
                                      Polynomial.natDegree (minpoly ℚ α)) :
                                  ℝ) +
                                ε) ≤
                          |Real.exp α - HDiv.hDiv (α := ℝ) (↑p : ℝ) (↑q : ℝ)| :=
  _root_.ExpAlpha.theoremA_trace_zero

public theorem problem_theoremA_even :
    ∀ (α : ℝ),
      IsIntegral ℚ α →
        α ≠ 0 →
          Eq (α := Polynomial ℚ) (Polynomial.comp (minpoly ℚ α) (-Polynomial.X)) (minpoly ℚ α) →
            ∀ (ε : ℝ),
              0 < ε →
                ∃ (c : ℝ),
                  0 < c ∧
                    ∀ (p : ℤ) (q : ℕ),
                      0 < q →
                        c /
                            HPow.hPow (α := ℝ) (↑q : ℝ)
                              ((↑(Polynomial.natDegree (minpoly ℚ α) *
                                      (Polynomial.natDegree (minpoly ℚ α) / 2 + 1)) :
                                  ℝ) +
                                ε) ≤
                          |Real.exp α - HDiv.hDiv (α := ℝ) (↑p : ℝ) (↑q : ℝ)| :=
  _root_.ExpAlpha.theoremA_even

public theorem problem_nA_eq_of_trace_ne_zero :
    ∀ (α : ℝ),
      IsIntegral ℚ α →
        Polynomial.nextCoeff (minpoly ℚ α) ≠ 0 →
          ExpAlpha.nA α = Polynomial.natDegree (minpoly ℚ α) + 1 :=
  _root_.ExpAlpha.nA_eq_of_trace_ne_zero

public theorem problem_nA_eq_finrank_Ekfun :
    ∀ (α : ℝ),
      IsIntegral ℚ α →
        ExpAlpha.nA α =
          Module.finrank ℂ
            ↥(Submodule.span ℂ
                (Set.range fun (k : Fin (Polynomial.natDegree (minpoly ℚ α) + 1)) ↦
                  ExpAlpha.Ekfun (minpoly ℚ α) (↑k : ℕ))) :=
  _root_.ExpAlpha.nA_eq_finrank_Ekfun
