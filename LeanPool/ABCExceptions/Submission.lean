/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ABCExceptions.Section2
public import LeanPool.ABCExceptions.Section4
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_abcConjecture_iff_countTriples :
    abcConjecture ↔ ∀ ε > 0, ε < 1 →
      (countTriples ε · : ℕ → ℝ) =O[Filter.atTop] (fun _ ↦ (1 : ℝ)) :=
  _root_.abcConjecture_iff_countTriples

public theorem problem_thm_4_point_3 :
    ∀ {d : ℕ} {δ ε ν : ℝ} {a b c : ℕ → ℝ},
      baseAssumptions d a →
        baseAssumptions d b →
          baseAssumptions d c →
            Bound4Point3 d ε a b →
              Bound4Point3 d ε a c →
                Bound4Point3 d ε b c →
                  Bound4Point4 d δ ε a b c →
                    Bound4Point5 d δ ε a →
                      Bound4Point5 d δ ε b →
                        Bound4Point5 d δ ε c →
                          FourierBound d δ ν a b →
                            FourierBound d δ ν a c →
                              FourierBound d δ ν b c →
                                DeterminantBound d δ ν a b →
                                  DeterminantBound d δ ν a c →
                                    DeterminantBound d δ ν b c →
                                      ThueBound d δ ν a b →
                                        ThueBound d δ ν a c →
                                          ThueBound d δ ν b c →
                                            GeometryBound d ε ν a b c →
                                              6 ≤ d → δ ≤ 1e-3 → 0 < ε → ε ≤ 1 / 100000 → ν ≤
                                                0.66 :=
  _root_.thm_4_point_3
