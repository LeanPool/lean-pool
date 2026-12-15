/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.NaslundCounterexample.Asymptotics
public import LeanPool.NaslundCounterexample.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_conjecture_fails :
    ∀ (n : ℕ),
      4 ∣ n →
        8 ≤ n →
          ¬∀ (A : Finset (Polynomial (ZMod 3))),
              NaslundCounterexample.DegreeBelow n A →
                NaslundCounterexample.SquareDifferenceFree A → A.card ≤ 3 ^ (3 * n / 4) :=
  _root_.NaslundCounterexample.conjecture_fails

public theorem problem_liminf_ge :
    16 / 21 ≤
      Filter.liminf
        (fun (n : ℕ) ↦
          Real.log (↑(NaslundCounterexample.maximumCardinality n) : ℝ) /
            ((↑n : ℝ) * Real.log 3))
        Filter.atTop :=
  _root_.NaslundCounterexample.liminf_ge
