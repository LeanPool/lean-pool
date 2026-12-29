/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic
meta import LeanPoolLinters.Challenge

/-! # Sun's four-square cubic conjecture -/

challenge_pair

/-- Four integer squares representing a natural number with the prescribed cubic relation. -/
public theorem four_square_cubic :
    ∀ (n : ℕ), ∃ w x y z : ℤ,
      w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
        ∃ m : ℕ, w + x + 2 * y - 4 * z = 2 * (m : ℤ) ^ 3 :=
  Sun273568.a273568_complete
