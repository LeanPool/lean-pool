/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.QuadraticIterates.ArchMath1992.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_section3_main :
    ∀ (a : ℤ),
      0 < a ∧ a % 4 = 1 ∨ 0 < a ∧ a % 4 = 2 ∨ a < 0 ∧ a % 4 = 0 ∧ ¬IsSquare (-a) →
        ∀ n ≥ 1,
          Nonempty (QuadraticIterates.GaloisGroup a n ≃* QuadraticIterates.WreathPower n) :=
  _root_.QuadraticIterates.section3_main
