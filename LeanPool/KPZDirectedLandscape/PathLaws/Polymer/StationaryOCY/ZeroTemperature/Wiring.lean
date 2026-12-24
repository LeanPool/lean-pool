/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.ZeroTemperature.CompactLaplace
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.ZeroTemperature.PathwiseLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.ZeroTemperature.UniformBounds
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.ZeroTemperature.UniformMeasurability
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.ZeroTemperature.LogGammaLimit

/-! # Wiring -/

@[expose] public section

/-!
# Unconditional zero-temperature helper contracts

Direct assembly of the accepted compact Laplace and pathwise cores
for R, `FE_blpp`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY.BF

/-- The compact-uniform pathwise zero-temperature limit under the polynomial
envelope; R, `FE_blpp`, `unif_coer`, and `as_zero`. -/
theorem free_energy_zero_temperature_pathwise
    (n : ℕ+) (α : ℝ) (M : R.Model α n.val)
    (A : ℝ) (hA : 1 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (J : Set ℝ) (hJ : IsCompact J) :
    Continuous (R.L M) ∧
    Filter.Tendsto (fun β => R.uniformError M β 0 J)
      R.zeroTemperatureLimit (𝓝 0) := by
  exact free_energy_zero_temperature_pathwise_of_deps compact_laplace n α M A hA hb J hJ

/-- Measurability of the free energies, last-passage profile, and compact
uniform errors; R, `FE_blpp`. -/
theorem zero_temperature_measurability
    (n : ℕ+) (α : ℝ)
    (P : Measure (R.Model α n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (J : Set ℝ) (hJ : IsCompact J) :
    (∀ β u, AEMeasurable (fun M => R.F M β u) P) ∧
    (∀ u, AEMeasurable (fun M => R.L M u) P) ∧
    ∀ (β : PositiveReal) (p : ℝ), 0 < p →
      AEMeasurable (fun M => R.uniformError M β 0 J ^ p) P := by
  exact zero_temperature_measurability_of_deps
    free_energy_zero_temperature_pathwise n α P hB J hJ

end PathLaws.StationaryOCY.BF

end
