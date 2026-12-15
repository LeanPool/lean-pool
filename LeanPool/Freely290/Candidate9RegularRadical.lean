/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.PrimeRadicalUpgrade
public import LeanPool.Freely290.OneTwoTwoCrossEscalationCore

/-! # Candidate 9 regular radical

Finite checks and representation data for escalation candidate 9.
-/


@[expose] public section
namespace Freely290

/-- The candidate 9 regular radical data used in the quadratic-form certificates. -/
def candidate9RegularRadical : PrimeNormRadicalLine oneTwoTwoCross 13
    where
  generator := ![2, -4, 1]
  position := 2
  unit := 2
  norm := by rw [oneTwoTwoCross_apply]; decide +kernel
  unit_coprime := by decide
  polar
    u := by
    refine ⟨(0) * u 0 + (-1) * u 1 + (0) * u 2, ?_⟩
    simp [QuadraticMap.polar, oneTwoTwoCross_apply, Matrix.vecHead, Matrix.vecTail]; ring
  line x
    hx := by
    obtain ⟨t, ht⟩ := hx
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := oneTwoTwoCross_thirteen_linear_coordinates ht
    intro j; fin_cases j <;> simp <;> omega

/-- The candidate 9 regular upgrade data used in the quadratic-form certificates. -/
def candidate9RegularUpgrade (c : OneTwoTwoCrossUpgradeCode) :
    PrimeRadicalUpgrade 13 oneTwoTwoCross (oneTwoTwoCrossUpgradeForm c)
    where
  cross := oneTwoTwoCrossUpgradeAdjugateCross c
  weight := 1 * oneTwoTwoCrossUpgradeDelta c
  diagonal := 52
  step := 2
  norm := by
    rw [oneTwoTwoCross_apply]
    simp [oneTwoTwoCrossUpgradeDelta, oneTwoTwoCrossUpgradeAdjugateCross]; ring
  complete u
    t := by
    rw [oneTwoTwoCross_apply, oneTwoTwoCrossUpgradeForm_apply]
    simp [oneTwoTwoCrossUpgradeDelta, oneTwoTwoCrossUpgradeAdjugateCross]; ring

end Freely290
