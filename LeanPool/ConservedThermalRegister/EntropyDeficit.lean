/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200VenueAgreement
public import LeanPool.ConservedThermalRegister.C200NativeOffHalfOnPhysicalLaw

/-! # Entropy Deficit -/

@[expose] public section

namespace C200.RegistrySurface
noncomputable section

open scoped ENNReal Topology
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
  simp only [capacity_eq, chargeMass_eq, thermalSite_eq]
  exact
    ⟨C200.NativeChargeJoin.thermal_integerCapacity_pos_off_half u T tp off,
      C200.NativeChargeJoin.thermal_chargeMass_off_half_bits u T tp off⟩

end
end C200.RegistrySurface
