/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.LeanPolyABC.Corollaries.FltCatalan
public import LeanPool.LeanPolyABC.MasonStothers
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_abc.{u_1} :
    ∀ {k : Type u_1} [Field k] [DecidableEq k] {a b c : Polynomial k},
      a ≠ 0 →
        b ≠ 0 →
          c ≠ 0 →
            IsCoprime a b →
              a + b + c = 0 →
                (Polynomial.derivative : Polynomial k → Polynomial k) a = 0 ∧
                    (Polynomial.derivative : Polynomial k → Polynomial k) b = 0 ∧
                      (Polynomial.derivative : Polynomial k → Polynomial k) c = 0 ∨
                  a.natDegree.max₃ b.natDegree c.natDegree + 1 ≤
                    (LeanPolyABC.radical (a * b * c)).natDegree :=
  _root_.LeanPolyABC.Polynomial.abc

public theorem problem_flt.{u_1} :
    ∀ {k : Type u_1} [Field k] {n : ℕ},
      3 ≤ n →
        ¬ringChar k ∣ n →
          ∀ {a b c : Polynomial k},
            a ≠ 0 →
              b ≠ 0 →
                c ≠ 0 →
                  IsCoprime a b →
                    a ^ n + b ^ n = c ^ n →
                      a.natDegree = 0 ∧ b.natDegree = 0 ∧ c.natDegree = 0 :=
  _root_.LeanPolyABC.Polynomial.flt
