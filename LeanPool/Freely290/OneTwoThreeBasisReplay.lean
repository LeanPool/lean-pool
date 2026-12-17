/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Freely290.SignedBasisReplay
public import LeanPool.Freely290.OneTwoThreeEscalationRepresentatives

/-! Replay the signed change-of-basis checks for the one-two-three forms. -/

@[expose] public section

namespace Freely290.OneTwoThreeBasisReplay

open SignedBasisReplay

private theorem oneTwoThree_signMatrix :
    ∀ key, oneTwoThreeUpgradeSignedPermutations key = signMatrix key := by
  intro key
  fin_cases key <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl

/-- Replay the one-two-three signed changes by comparing their cross coefficients. -/
scoped instance (priority := high) oneTwoThreeDecidable
    (a b : OneTwoThreeUpgradeCode) (key : Fin 8) :
    Decidable (matrixChangeOfBasisCheck (oneTwoThreeUpgradeMatrix a) (oneTwoThreeUpgradeMatrix b)
      (oneTwoThreeUpgradeSignedPermutations key) = true) :=
  decidable_of_iff (crossCheck key (oneTwoThreeUpgradeA a) (oneTwoThreeUpgradeA b) = true) (by
    rw [oneTwoThree_signMatrix]
    exact crossCheck_eq_true 3 10 key (oneTwoThreeUpgradeA a) (oneTwoThreeUpgradeA b))

end Freely290.OneTwoThreeBasisReplay
