/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FourAP.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_fourAPFree_positive_permutation :
    ∃ (f : ℕ+ ≃ ℕ+),
      ∀ (i j k l : ℕ+),
        i < j →
          j < k →
            k < l →
              ∀ (a r : ℤ),
                r ≠ 0 →
                  ¬((↑(↑((f : ℕ+ → ℕ+) i) : ℕ) : ℤ) = a ∧
                      (↑(↑((f : ℕ+ → ℕ+) j) : ℕ) : ℤ) = a + r ∧
                        (↑(↑((f : ℕ+ → ℕ+) k) : ℕ) : ℤ) = a + 2 * r ∧
                          (↑(↑((f : ℕ+ → ℕ+) l) : ℕ) : ℤ) = a + 3 * r) :=
  _root_.FourAP.exists_fourAPFree_positive_permutation
