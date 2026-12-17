/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200VenueModel
public import LeanPool.ConservedThermalRegister.C200NativeOffHalfOnPhysicalLaw

/-! # Entropy Deficit -/

@[expose] public section

namespace C200.RegistrySurface
noncomputable section

open scoped ENNReal Topology
private theorem F_native (d : ℕ) : F d = U3.F d := by
  induction d using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h0 h1 => simp only [F, U3.F, h0, h1]

private theorem raw_native (d : ℕ) (x : Fin d → ℤ) : raw d x = U3.raw d x := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [raw, U3.raw, F_native, ih]

private theorem integerCharge_native (w : ℤ → ℝ≥0∞) (d : ℕ) :
    integerCharge w d = C200.Physical.integerCharge w d :=
  by
  unfold integerCharge C200.Physical.integerCharge
  change epush _ _ = epush _ _
  congr 1
  funext x
  change ((raw d x : ℤ) : ZMod (2 ^ d)) = (U3.raw d x : ℤ)
  rw [raw_native]

private theorem chargeMass_native (w : ℤ → ℝ≥0∞) (d : ℕ) :
    chargeMass w d = C200.Physical.chargeMass w d :=
  by
  funext g
  unfold chargeMass C200.Physical.chargeMass
  rw [integerCharge_native]

private theorem capacity_native (w : ℤ → ℝ≥0∞) :
    integerCapacity w = C200.Physical.integerCapacity w :=
  by
  unfold integerCapacity C200.Physical.integerCapacity
  simp only [chargeMass_native]
  rfl

/-- Off-half, the native Gaussian rotor has positive information capacity and
its untruncated integer-charge entropy has a uniform linear deficit eventually. -/
theorem native_off_half_capacity_and_deficit :
    ∀ (u T : ℝ),
      0 < T →
        ¬HalfGate u →
          0 < integerCapacity (thermalSite u T) ∧
            ∃ ε : ℝ,
              0 < ε ∧
                ∃ K : ℕ,
                  ∀ d : ℕ,
                    K ≤ d → Hfin (chargeMass (thermalSite u T) d) ≤ (d : ℝ) * (1 - ε) :=
  by
  intro u T tp off
  simp only [capacity_native, chargeMass_native]
  exact
    ⟨C200.NativeChargeJoin.thermal_integerCapacity_pos_off_half u T tp off,
      C200.NativeChargeJoin.thermal_chargeMass_off_half_bits u T tp off⟩

end
end C200.RegistrySurface
