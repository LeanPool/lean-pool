/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Freely290.SignedBasisReplay
public import LeanPool.Freely290.OneTwoFourEscalationRepresentatives

/-! Replay the signed change-of-basis checks for the one-two-four forms. -/

@[expose] public section

namespace Freely290.OneTwoFourBasisReplay

open SignedBasisReplay

private theorem oneTwoFour_signMatrix :
    ∀ key, oneTwoFourUpgradeSignedPermutations key = signMatrix key := by
  intro key
  fin_cases key <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl

/-- Replay the one-two-four signed changes by comparing their cross coefficients. -/
scoped instance (priority := high) oneTwoFourDecidable (a b : OneTwoFourUpgradeCode) (key : Fin 8) :
    Decidable (matrixChangeOfBasisCheck (oneTwoFourUpgradeMatrix a) (oneTwoFourUpgradeMatrix b)
      (oneTwoFourUpgradeSignedPermutations key) = true) :=
  decidable_of_iff (crossCheck key (oneTwoFourUpgradeA a) (oneTwoFourUpgradeA b) = true) (by
    rw [oneTwoFour_signMatrix]
    exact crossCheck_eq_true 4 14 key (oneTwoFourUpgradeA a) (oneTwoFourUpgradeA b))

end Freely290.OneTwoFourBasisReplay
