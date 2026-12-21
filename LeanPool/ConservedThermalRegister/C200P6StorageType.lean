/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6MergedNativeModel

/-! # storage and readout Storage Type -/

@[expose] public section

namespace C200.P6.Public
open C200.Protected.Tape C200.RegistrySurface Filter

/-- One generated and fully billed code at every sufficiently large depth. -/
def meteredStorageAndThreeTasksType {u T : ℝ} (U : Name u) (Temp : Name T) : Prop :=
  0 < T → ∀ {r : ℝ}, 0 < r → r < integerCapacity (thermalSite u T) →
    let k := additionalReports (integerCapacity (thermalSite u T)) r
    ∃ A : ℕ, ∃ ri ro : ℚ, 0 < ri ∧ 0 < ro ∧ ri < 1 ∧ ro < 1 ∧
      ∃ M prec num den : ℕ, 0 < M ∧ 0 < prec ∧ 0 < den ∧ ∃ c : ℝ, 0 < c ∧
        ∃ cap : Polynomial ℕ, ∀ᶠ D : ℕ in atTop,
          let L := Setup.blockLength M D
          let n := D / L
          let q := Setup.schedule ro n
          let code := Setup.setupPipeline U Temp k ri M prec num den A D
          MeteredChannelAt (n := n) (q := q) (b := D % L) code.post.table code.post.flags
              code.fee cap u T r c D ∧
            OperatingAt (k + 1) D u T ∧ P6Ideal.PrintedOriginBounds D u T ∧
              P6Ideal.PrintedCommandBounds D u T

end C200.P6.Public
