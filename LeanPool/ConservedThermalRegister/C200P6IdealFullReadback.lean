/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6IdealNativeReadback
public import LeanPool.ConservedThermalRegister.C200P6FrozenJoin

/-! # storage and readout Ideal Full Readback -/

@[expose] public section

noncomputable section
namespace C200.P6Ideal.Native
open C200.RegistrySurface
open scoped ENNReal

theorem originBase_eq (u T : ℝ) : originBase u T = C200.Physical.Patch.Array.originBase u T :=
  rfl
theorem liftBase_eq (u T : ℝ) : liftBase u T = C200.Physical.Patch.Array.liftBase u T :=
  by
  simp only [liftBase, C200.Physical.Patch.Array.liftBase, capacity_eq]
  rfl
theorem fairOriginAt_iff (D : ℕ) (u T : ℝ) :
    FairOriginAt D u T ↔ C200.Physical.Patch.Array.FairOriginAt D u T :=
  by
  simp only [FairOriginAt, C200.Physical.Patch.Array.FairOriginAt, experiment_eq,
    chargeMass_eq, originBase_eq, liftBase_eq, loss_eq, originDecoder_eq]
  rfl
theorem printedOriginBounds_iff (D : ℕ) (u T : ℝ) :
    PrintedOriginBounds D u T ↔ C200.Physical.Patch.Array.PrintedOriginBounds D u T :=
  by
  simp only [PrintedOriginBounds, C200.Physical.Patch.Array.PrintedOriginBounds,
    experiment_eq, chargeMass_eq, rho_eq, loss_eq, originDecoder_eq, capacity_eq]
  rfl
theorem uncodedFair_eq {d : ℕ} (w : ℤ → ℝ≥0∞) (dec : G d → G d → ℝ≥0∞) :
    uncodedFair w dec = C200.Physical.Patch.Array.uncodedFair w dec := by
  simp only [uncodedFair, C200.Physical.Patch.Array.uncodedFair, integerCharge_eq]
theorem guessShift_eq {d : ℕ} (z y g : G d) :
    guessShift z y g = C200.Physical.Patch.Array.guessShift z y g :=
  rfl
theorem parityPeak_eq (w : ℤ → ℝ≥0∞) :
    parityPeak w = C200.Physical.Patch.Array.parityPeak w :=
  rfl
theorem printedCommandBounds_iff (D : ℕ) (u T : ℝ) :
    PrintedCommandBounds D u T ↔ C200.Physical.Patch.Array.PrintedCommandBounds D u T :=
  by
  simp only [PrintedCommandBounds, C200.Physical.Patch.Array.PrintedCommandBounds,
    uncodedFair_eq, integerCharge_eq, parityPeak_eq,
    show (@guessShift D) = (@C200.Physical.Patch.Array.guessShift D) from
        funext fun z => funext fun y => funext fun g => guessShift_eq z y g]
  rfl
end C200.P6Ideal.Native
