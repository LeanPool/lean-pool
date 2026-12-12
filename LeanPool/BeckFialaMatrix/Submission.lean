/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.BeckFialaMatrix.Basic
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_rounding :
    ∀ {m N t : ℕ},
      1 ≤ t →
        ∀ (A : Fin m → Fin N → ℤ),
          (∀ (j : Fin m) (i : Fin N), A j i = 0 ∨ A j i = 1) →
            (∀ (i : Fin N), Finset.card (α := Fin m) {j : Fin m | A j i = 1} ≤ t) →
              ∀ (x : Fin N → ℚ),
                (∀ (i : Fin N), 0 ≤ x i ∧ x i ≤ 1) →
                  ∃ (y : Fin N → ℤ),
                    (∀ (i : Fin N), y i = 0 ∨ y i = 1) ∧
                      ∀ (j : Fin m),
                        LT.lt (α := ℚ) |∑ i : Fin N, (↑(A j i) : ℚ) * ((↑(y i) : ℚ) - x i)|
                          (↑t : ℚ) :=
  _root_.BeckFialaMatrix.exists_rounding
