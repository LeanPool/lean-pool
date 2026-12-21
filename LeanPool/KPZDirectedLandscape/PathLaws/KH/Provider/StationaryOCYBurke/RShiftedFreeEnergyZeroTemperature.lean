/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.ZeroTemperature.ShiftedLimits
public import LeanPool.KPZDirectedLandscape.PathLaws.KH.Provider.StationaryOCYBurke.RFreeEnergyZeroTemperature

/-! # R shifted free energy zero temperature -/

@[expose] public section

/-! Proof provider for `PathLaws.StationaryOCY.R.shifted_free_energy_zero_temperature`, the frozen anchor
`PathLaws/Frozen/KH/StationaryOCYBurke/RShiftedFreeEnergyZeroTemperature.lean`. Source: The stationary alpha = 1 input after relabeling B_k,...,B_n: compact-uniform finite-moment convergence at every starting level, including the terminal level where both energies equal B_n; Z, `eq:shifted-zero-temperature-limit`, from R, `FE_blpp`. A general compact set is contained in a compact interval, so no interval condition is added to Zhang's statement. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY.R

/-- The stationary alpha = 1 input after relabeling B_k,...,B_n: compact-uniform finite-moment convergence at every starting level, including the terminal level where both energies equal B_n; Z, `eq:shifted-zero-temperature-limit`, from R, `FE_blpp`. A general compact set is contained in a compact interval, so no interval condition is added to Zhang's statement. -/
theorem shifted_free_energy_zero_temperature_provider (n : ℕ+)
    (P : Measure (Model 1 n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : Model 1 n.val => M.val i) P)
    (k : Fin (n.val + 1)) (J : Set ℝ) (hJ : IsCompact J) (p : ℝ) (hp : 0 < p) :
    (∀ β : PositiveReal,
      AEMeasurable (fun M => uniformError M β k J ^ p) P ∧
        (∫⁻ M, uniformError M β k J ^ p ∂P) < ∞) ∧
      Filter.Tendsto (fun β : PositiveReal => ∫⁻ M, uniformError M β k J ^ p ∂P)
        zeroTemperatureLimit (𝓝 0) := by
  exact shifted_free_energy_zero_temperature_of_deps
    free_energy_zero_temperature_provider BF.zero_temperature_measurability
    n P hB hind k J hJ p hp

end PathLaws.StationaryOCY.R

end
