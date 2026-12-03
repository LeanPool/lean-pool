/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23DivisibleCosetLift
public import LeanPool.Freely290.Candidate23BundledGrouped154Genus1
public import LeanPool.Freely290.Candidate23BundledGrouped154Genus2

/-! # Candidate 23 bundled divisible 154 coset tail

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

/-- The orthogonal-tail input or witness data for candidate 23 bundled divisible 154 coset tail.
-/
def candidate23BundledDivisible154CosetTail (c : Candidate23FullUpgradeCode) (D : ℕ)
    (hd : candidate23FullUpgradeDelta c = 31 * (D : ℤ)) (a b : Fin 77 → ℕ)
    (checked :
      ∀ r : Fin 77,
        PrimeDivisibleCosetRow 31 77
          [2, 8, 11, 18, 22, 29, 30, 32, 39, 43, 44, 46, 50, 51, 57, 65, 72, 74] D r.val
          (a r) (b r)) :
    PeriodicShiftTailRepresentation (candidate23FullUpgradeMatrix c)
    where
  period := 77
  period_pos := by decide
  cost r := D * (b r) ^ 2
  represents n hs
    hbound := by
    let r : Fin 77 := ⟨n % 77, by omega⟩
    obtain ⟨h, ht, hu, hg⟩ :=
      primeDivisibleCosetRow_exists (n := n) (a := a r) (b := b r) (checked r) hbound
    apply candidate23DivisibleCosetLift c D hd ht
    obtain ⟨i, hi⟩ := detSixtyTwo_represents_in_family_of_unit hu
    apply matrixSubformCheck_represents candidate23DivisibleSeedBridge
    fin_cases i
    · exact hi
    · exact candidate23BundledGrouped154Genus1_represents hg hi
    · exact candidate23BundledGrouped154Genus2_represents hg hi

end Freely290
