/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25DivisibleCosetLift
public import LeanPool.Freely290.Candidate25BundledGrouped030Genus1
public import LeanPool.Freely290.Candidate25BundledGrouped030Genus2

/-! # Candidate 25 bundled divisible 030 coset tail

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

/-- The orthogonal-tail input or witness data for candidate 25 bundled divisible 030 coset tail.
-/
def candidate25BundledDivisible030CosetTail (c : Candidate25FullUpgradeCode) (D : ℕ)
    (hd : candidate25FullUpgradeDelta c = 29 * (D : ℤ)) (a b : Fin 15 → ℕ)
    (checked :
      ∀ r : Fin 15,
        PrimeDivisibleCosetRow 29 15 [0, 1, 4, 6, 7, 9, 10, 11, 13, 14] D r.val (a r)
          (b r)) :
    PeriodicShiftTailRepresentation (candidate25FullUpgradeMatrix c)
    where
  period := 15
  period_pos := by decide
  cost r := D * (b r) ^ 2
  represents n hs
    hbound := by
    let r : Fin 15 := ⟨n % 15, by omega⟩
    obtain ⟨h, ht, hu, hg⟩ :=
      primeDivisibleCosetRow_exists (n := n) (a := a r) (b := b r) (checked r) hbound
    apply candidate25DivisibleCosetLift c D hd ht
    obtain ⟨i, hi⟩ := detFiftyEight_represents_in_family_of_unit hu
    apply matrixSubformCheck_represents candidate25DivisibleSeedBridge
    fin_cases i
    · exact hi
    · exact candidate25BundledGrouped030Genus1_represents hg hi
    · exact candidate25BundledGrouped030Genus2_represents hg hi

end Freely290
