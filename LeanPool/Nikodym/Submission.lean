/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Nikodym.Nikodym.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_card_ge_pow_sub.{u_1} :
    ∀ {F : Type u_1} [Field F] [Fintype F] {d : ℕ},
      2 ≤ d →
        ∀ (N : Finset (Fin d → F)),
          Nikodym.IsNikodym N →
            HPow.hPow (α := ℝ) (↑(Fintype.card F) : ℝ) d -
                (8 * HPow.hPow (α := ℝ) (↑d : ℝ) 2 + 1) *
                  HPow.hPow (α := ℝ) (↑(Fintype.card F) : ℝ)
                    ((↑d : ℝ) - 2 ^ (1 - (↑d : ℝ))) ≤
              (↑N.card : ℝ) :=
  _root_.Nikodym.card_ge_pow_sub

public theorem problem_exists_isNikodym_card_le :
    ∀ {d : ℕ},
      2 ≤ d →
        ∀ {ε : ℝ},
          0 < ε →
            ∃ (q₀ : ℕ),
              ∀ (F : Type) [Field F] [Fintype F],
                Nat.Prime (Fintype.card F) →
                  q₀ ≤ Fintype.card F →
                    ∃ (N : Finset (Fin d → F)),
                      Nikodym.IsNikodym N ∧
                        (↑N.card : ℝ) ≤
                          HPow.hPow (α := ℝ) (↑(Fintype.card F) : ℝ) d -
                            HPow.hPow (α := ℝ) (↑(Fintype.card F) : ℝ)
                              ((↑d : ℝ) - 2 ^ (1 - (↑d : ℝ)) - ε) :=
  _root_.Nikodym.exists_isNikodym_card_le
