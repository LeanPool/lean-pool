/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.LatinQuarter.Textbook
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_completions_even :
    ∀ {n : ℕ} (T : Finset (Fin n × Fin n × Fin n)),
      T.card < n * n / 4 → Even (LatinQuarter.Textbook.numCompletions T) :=
  _root_.LatinQuarter.Textbook.completions_even

public theorem problem_scs_eq_quarter :
    ∀ (n : ℕ),
      0 < n →
        LatinQuarter.Textbook.scs n = n * n / 4 ∧
          LatinQuarter.Textbook.scsOf (LatinQuarter.Textbook.cyclicSquare n) = n * n / 4 :=
  _root_.LatinQuarter.Textbook.scs_eq_quarter
