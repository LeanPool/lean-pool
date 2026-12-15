/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.PrimeRadicalUpgrade
public import LeanPool.Freely290.OneTwoFiveNeighborEighteenEscalationCore

/-! # Candidate 18 regular radical

Finite checks and representation data for escalation candidate 18.
-/


@[expose] public section
namespace Freely290

/-- The candidate 18 regular radical data used in the quadratic-form certificates. -/
def candidate18RegularRadical : PrimeNormRadicalLine oneTwoFiveNeighborEighteen 7
    where
  generator := ![-2, 2, 1]
  position := 2
  unit := 3
  norm := by rw [oneTwoFiveNeighborEighteen_apply]; decide +kernel
  unit_coprime := by decide
  polar
    u := by
    refine ⟨(-1) * u 0 + (1) * u 1 + (2) * u 2, ?_⟩
    simp [QuadraticMap.polar, oneTwoFiveNeighborEighteen_apply, Matrix.vecHead,
        Matrix.vecTail];
      ring
  line x
    hx := by
    obtain ⟨t, ht⟩ := hx
    have hh :=
      oneOneTwoCross_seven_linear_coordinates (x := oneTwoFiveEighteenForward x) (n :=
        3 * t) (by rw [oneTwoFiveEighteenForward_value, ht]; ring)
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hh
    simp only [oneTwoFiveEighteenForward, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] at hu hv
    change 2 * (-x 0 + x 1 - x 2) + (x 0 - x 1 - 2 * x 2) = 7 * v at hv
    have hb : (7 : ℤ) ∣ x 1 - 2 * x 2 :=
      by
      refine ⟨5 * (v - u) - 2 * (x 1 - 2 * x 2), ?_⟩
      linear_combination 5 * (hv - hu)
    obtain ⟨k, hk⟩ := hb
    intro j; fin_cases j <;> simp <;> omega

/-- The candidate 18 regular upgrade data used in the quadratic-form certificates. -/
def candidate18RegularUpgrade (c : OneTwoFiveNeighborEighteenUpgradeCode) :
    PrimeRadicalUpgrade 7 oneTwoFiveNeighborEighteen
      (oneTwoFiveNeighborEighteenUpgradeForm c)
    where
  cross := oneTwoFiveNeighborEighteenUpgradeAdjugateCross c
  weight := 3 * oneTwoFiveNeighborEighteenUpgradeDelta c
  diagonal := 252
  step := 6
  norm := by
    rw [oneTwoFiveNeighborEighteen_apply]
    simp [oneTwoFiveNeighborEighteenUpgradeDelta,
      oneTwoFiveNeighborEighteenUpgradeAdjugateCross];
    ring
  complete u
    t :=
    by
    rw [oneTwoFiveNeighborEighteen_apply, oneTwoFiveNeighborEighteenUpgradeForm_apply]
    simp [oneTwoFiveNeighborEighteenUpgradeDelta,
      oneTwoFiveNeighborEighteenUpgradeAdjugateCross];
    ring

end Freely290
