/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister
meta import LeanPoolLinters.Challenge

/-! # Full-charge entropy and metered storage results -/

challenge_pair

open C200.RegistrySurface C200.Protected.Tape
open scoped Topology

/-- Off-half positivity and eventual linear entropy deficit for the full integer charge. -/
public theorem problem_native_off_half_capacity_and_deficit :
    ∀ (u T : ℝ), 0 < T → ¬ HalfGate u →
      0 < integerCapacity (thermalSite u T) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∃ K : ℕ, ∀ d : ℕ, K ≤ d →
        Hfin (chargeMass (thermalSite u T) d) ≤ (d : ℝ) * (1 - ε) :=
  _root_.C200.RegistrySurface.native_off_half_capacity_and_deficit

/-- Metered coding and readout together with the two ideal comparisons. -/
public theorem problem_metered_storage_and_three_tasks :
    ∀ {u T : ℝ} (U : Name u) (Temp : Name T),
      C200.P6.Public.meteredStorageAndThreeTasksType U Temp :=
  _root_.C200.P6.Public.metered_storage_and_three_tasks
