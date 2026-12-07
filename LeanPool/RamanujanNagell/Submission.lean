/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.RamanujanNagell.Basic
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_ramanujanNagellExact :
    ∀ (x : ℤ) (n : ℕ),
      x ^ 2 + 7 = 2 ^ n ↔
        (x, n) = (1, 3) ∨
          (x, n) = (-1, 3) ∨
            (x, n) = (3, 4) ∨
              (x, n) = (-3, 4) ∨
                (x, n) = (5, 5) ∨
                  (x, n) = (-5, 5) ∨
                    (x, n) = (11, 7) ∨
                      (x, n) = (-11, 7) ∨ (x, n) = (181, 15) ∨ (x, n) = (-181, 15) :=
  _root_.ramanujanNagellExact
