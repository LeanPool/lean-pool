/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Freely290.OneOneThreeNeighborEscalationCore
public import LeanPool.Freely290.OneOneThreeNeighborSevenEscalationCore

/-! Evaluate the sparse neighbor forms directly when checking finite witness blocks. -/

@[expose] public section

namespace Freely290.NeighborWitnessReplay

/-- Evaluate the two neighbor forms from their cross coefficients. -/
def formValue (cross : Fin 3 → ℤ) (crossOneTwo : ℤ) (x : Fin 4 → ℤ) : ℤ :=
  x 0 ^ 2 + x 0 * x 1 + 2 * x 1 ^ 2 + crossOneTwo * x 1 * x 2 + 3 * x 2 ^ 2 +
    x 3 * (6 * x 3 + cross 0 * x 0 + cross 1 * x 1 + cross 2 * x 2)

theorem formValue_neighbor (c : OneOneThreeNeighborUpgradeCode) (x : Fin 4 → ℤ) :
    formValue (oneOneThreeNeighborUpgradeA c) (-3) x =
      matrixValue (oneOneThreeNeighborUpgradeMatrix c) x := by
  rw [matrixValue_eq_form, ← oneOneThreeNeighborUpgradeForm, oneOneThreeNeighborUpgradeForm_apply]
  unfold formValue
  ring

theorem formValue_neighborSeven (c : OneOneThreeNeighborSevenUpgradeCode) (x : Fin 4 → ℤ) :
    formValue (oneOneThreeNeighborSevenUpgradeA c) 0 x =
      matrixValue (oneOneThreeNeighborSevenUpgradeMatrix c) x := by
  rw [matrixValue_eq_form, ← oneOneThreeNeighborSevenUpgradeForm,
    oneOneThreeNeighborSevenUpgradeForm_apply]
  unfold formValue
  ring

/-- Replay one block of witnesses for values congruent to six modulo nine. -/
def blockCheck (value : (Fin 4 → ℤ) → ℤ) (bound block : ℕ)
    (witnesses : Fin 32 → Fin 4 → ℤ) : Bool :=
  (List.finRange 32).all fun i ↦
    let expected := 9 * (32 * block + i.val) + 6
    !(decide (expected ≤ bound)) || (value (witnesses i) == (expected : ℤ))

theorem blockCheck_eq_true (value : (Fin 4 → ℤ) → ℤ) (bound block : ℕ)
    (witnesses : Fin 32 → Fin 4 → ℤ) :
    blockCheck value bound block witnesses = true ↔
      ∀ r : Fin 32, 9 * (32 * block + r.val) + 6 ≤ bound →
        value (witnesses r) = ((9 * (32 * block + r.val) + 6 : ℕ) : ℤ) := by
  simp only [blockCheck, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq,
    or_iff_not_imp_left, not_not]

theorem neighborBlock_eq_true (c : OneOneThreeNeighborUpgradeCode)
    (block : ℕ) (witnesses : Fin 32 → Fin 4 → ℤ) :
    blockCheck (formValue (oneOneThreeNeighborUpgradeA c) (-3))
        (4 * oneOneThreeNeighborUpgradeTailCoefficient c) block witnesses = true ↔
      oneOneThreeNeighborUpgradeBlockCheck c block witnesses = true := by
  rw [blockCheck_eq_true]
  constructor
  · intro checked
    unfold oneOneThreeNeighborUpgradeBlockCheck
    exact decide_eq_true fun r hr ↦ (formValue_neighbor c (witnesses r)).symm.trans (checked r hr)
  · intro checked r hr
    exact (formValue_neighbor c (witnesses r)).trans
      (oneOneThreeNeighborUpgradeBlockCheck_sound checked r hr)

theorem neighborSevenBlock_eq_true (c : OneOneThreeNeighborSevenUpgradeCode)
    (block : ℕ) (witnesses : Fin 32 → Fin 4 → ℤ) :
    blockCheck (formValue (oneOneThreeNeighborSevenUpgradeA c) 0)
        (oneOneThreeNeighborSevenUpgradeInitialBound c) block witnesses = true ↔
      oneOneThreeNeighborSevenUpgradeBlockCheck c block witnesses = true := by
  rw [blockCheck_eq_true]
  constructor
  · intro checked
    unfold oneOneThreeNeighborSevenUpgradeBlockCheck
    exact decide_eq_true fun r hr ↦
      (formValue_neighborSeven c (witnesses r)).symm.trans (checked r hr)
  · intro checked r hr
    exact (formValue_neighborSeven c (witnesses r)).trans
      (oneOneThreeNeighborSevenUpgradeBlockCheck_sound checked r hr)

/-- Use the sparse quadratic polynomial when checking the first neighbor's witness blocks. -/
scoped instance (priority := high) neighborBlockDecidable
    (c : OneOneThreeNeighborUpgradeCode) (block : ℕ) (witnesses : Fin 32 → Fin 4 → ℤ) :
    Decidable (oneOneThreeNeighborUpgradeBlockCheck c block witnesses = true) :=
  decidable_of_iff _ (neighborBlock_eq_true c block witnesses)

/-- Use the sparse quadratic polynomial when checking the seventh neighbor's witness blocks. -/
scoped instance (priority := high) neighborSevenBlockDecidable
    (c : OneOneThreeNeighborSevenUpgradeCode) (block : ℕ) (witnesses : Fin 32 → Fin 4 → ℤ) :
    Decidable (oneOneThreeNeighborSevenUpgradeBlockCheck c block witnesses = true) :=
  decidable_of_iff _ (neighborSevenBlock_eq_true c block witnesses)

end Freely290.NeighborWitnessReplay
