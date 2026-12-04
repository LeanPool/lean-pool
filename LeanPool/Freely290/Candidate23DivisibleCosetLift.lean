/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.PrimeDivisibleCosetRow
public import LeanPool.Freely290.Candidate23CosetLift
public import LeanPool.Freely290.DetSixtyTwoPeriodicFamily
public import LeanPool.Freely290.RationalPeriodicAdaptiveTail

/-! # Candidate 23 divisible coset lift

Finite checks and representation data for escalation candidate 23.
-/

@[expose] public section
namespace Freely290

theorem candidate23DivisibleSeedBridge : matrixSubformCheck candidate23FullSeedMatrix
    (detSixtyTwoFamilySources 0) ![![1, 0, 1], ![0, -1, 0], ![0, 0, 1]] = true := by decide +kernel

theorem candidate23DivisibleCosetLift (c : Candidate23FullUpgradeCode) (D : ℕ)
    (hd : candidate23FullUpgradeDelta c = 31 * (D : ℤ))
    {n h : ℕ} (ht : D * h ^ 2 ≤ n) (hn : Represents candidate23FullSeed (n - D * h ^ 2)) :
    Represents (candidate23FullUpgradeForm c) n := by
  obtain ⟨x, hx⟩ := hn
  apply candidate23_represents_of_prime_coset c (h : ℤ) ((31 : ℤ) • x)
  rw [QuadraticMap.map_smul, hx, hd, Nat.cast_sub ht]
  simp only [smul_eq_mul]
  push_cast
  ring

end Freely290
