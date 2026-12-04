/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.PrimeRadicalUpgrade
public import LeanPool.Freely290.OneOneThreeCrossEscalationCore

/-! # Candidate 5 regular radical

Finite checks and representation data for escalation candidate 5.
-/


@[expose] public section
namespace Freely290

/-- The candidate 5 regular radical data used in the quadratic-form certificates. -/
def candidate5RegularRadical : PrimeNormRadicalLine oneOneThreeCross 11
    where
  generator := ![0, 5, 1]
  position := 2
  unit := 3
  norm := by rw [oneOneThreeCross_apply]; decide +kernel
  unit_coprime := by decide
  polar
    u := by
    refine ⟨(0) * u 0 + (1) * u 1 + (1) * u 2, ?_⟩
    simp [QuadraticMap.polar, oneOneThreeCross_apply, Matrix.vecHead, Matrix.vecTail]; ring
  line x
    hx := by
    obtain ⟨t, ht⟩ := hx
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := oneOneThreeCross_eleven_linear_coordinates ht
    intro j; fin_cases j <;> simp <;> omega

/-- The candidate 5 regular upgrade data used in the quadratic-form certificates. -/
def candidate5RegularUpgrade (c : OneOneThreeCrossUpgradeCode) :
    PrimeRadicalUpgrade 11 oneOneThreeCross (oneOneThreeCrossUpgradeForm c)
    where
  cross := oneOneThreeCrossUpgradeAdjugateCross c
  weight := 1 * oneOneThreeCrossUpgradeDelta c
  diagonal := 88
  step := 2
  norm := by
    rw [oneOneThreeCross_apply]
    simp [oneOneThreeCrossUpgradeDelta, oneOneThreeCrossUpgradeAdjugateCross]; ring
  complete u
    t := by
    rw [oneOneThreeCross_apply, oneOneThreeCrossUpgradeForm_apply]
    simp [oneOneThreeCrossUpgradeDelta, oneOneThreeCrossUpgradeAdjugateCross]; ring

end Freely290
