/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.GranvilleMoore.MooreDeterminant
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_not_pow_succ_dvd_det_mooreMatrix_iff :
    ∀ {p d : ℕ},
      Nat.Prime p →
        Odd p →
          1 ≤ d →
            d ≤ p →
              ∀ {x : Fin d → ℤ},
                (∀ (j : Fin d), ¬(↑p : ℤ) ∣ x j) →
                  ∀ {q : Fin d → ℤ},
                    (∀ (j : Fin d), GranvilleMoore.fermatQuotient p (x j) = (↑(q j) : ℚ)) →
                      (GranvilleMoore.mooreMatrix p x).det ≠ 0 →
                        (¬HPow.hPow (α := ℤ) (↑p : ℤ) ((d + 1).choose 3 + 1) ∣
                              (GranvilleMoore.mooreMatrix p x).det ↔
                          Function.Injective (β := ZMod p) fun (j : Fin d) ↦
                            (↑(q j) : ZMod p)) :=
  _root_.GranvilleMoore.not_pow_succ_dvd_det_mooreMatrix_iff
