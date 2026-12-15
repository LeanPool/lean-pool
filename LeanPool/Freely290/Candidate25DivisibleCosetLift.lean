/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.PrimeDivisibleCosetRow
public import LeanPool.Freely290.Candidate25CosetLift
public import LeanPool.Freely290.DetFiftyEightPeriodicFamily
public import LeanPool.Freely290.RationalPeriodicAdaptiveTail

/-! # Candidate 25 divisible coset lift

Finite checks and representation data for escalation candidate 25.
-/

@[expose] public section
namespace Freely290

theorem candidate25DivisibleSeedBridge : matrixSubformCheck candidate25FullSeedMatrix
    (detFiftyEightFamilySources 0) ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] = true := by decide +kernel

theorem candidate25DivisibleCosetLift (c : Candidate25FullUpgradeCode) (D : ℕ)
    (hd : candidate25FullUpgradeDelta c = 29 * (D : ℤ))
    {n h : ℕ} (ht : D * h ^ 2 ≤ n) (hn : Represents candidate25FullSeed (n - D * h ^ 2)) :
    Represents (candidate25FullUpgradeForm c) n := by
  obtain ⟨x, hx⟩ := hn
  apply candidate25_represents_of_prime_coset c (h : ℤ) ((29 : ℤ) • x)
  rw [QuadraticMap.map_smul, hx, hd, Nat.cast_sub ht]
  simp only [smul_eq_mul]
  push_cast
  ring

end Freely290
