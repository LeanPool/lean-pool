/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200VenueModel
public import LeanPool.ConservedThermalRegister.SpatialLimit
public import LeanPool.ConservedThermalRegister.ThermalOrigin

/-! # Agreement between the registry and native charge models -/

@[expose] public section

namespace C200.RegistrySurface
noncomputable section
open scoped ENNReal

theorem recurrence_eq (d : ℕ) : F d = U3.F d := by
  induction d using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h0 h1 => simp only [F, U3.F, h0, h1]

theorem raw_eq (d : ℕ) (x : Fin d → ℤ) : raw d x = U3.raw d x := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [raw, U3.raw, recurrence_eq, ih]

theorem integerCharge_eq (w : ℤ → ℝ≥0∞) (d : ℕ) :
    integerCharge w d = C200.Physical.integerCharge w d :=
  by
  unfold integerCharge C200.Physical.integerCharge
  change epush _ _ = epush _ _
  congr 1
  funext x
  change ((raw d x : ℤ) : ZMod (2 ^ d)) = (U3.raw d x : ℤ)
  rw [raw_eq]

theorem chargeMass_eq (w : ℤ → ℝ≥0∞) (d : ℕ) :
    chargeMass w d = C200.Physical.chargeMass w d :=
  by
  funext g
  unfold chargeMass C200.Physical.chargeMass
  rw [integerCharge_eq]

theorem capacity_eq (w : ℤ → ℝ≥0∞) :
    integerCapacity w = C200.Physical.integerCapacity w :=
  by
  unfold integerCapacity C200.Physical.integerCapacity
  simp only [chargeMass_eq]
  rfl

theorem thermalSite_eq (u T : ℝ) : thermalSite u T = C200.Physical.thermalSite u T :=
  rfl

end
end C200.RegistrySurface
