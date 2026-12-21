/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.ZeroTemperature.Wiring

/-! # R free energy zero temperature ae -/

@[expose] public section

/-! Proof provider for `PathLaws.StationaryOCY.R.free_energy_zero_temperature_ae`, the frozen anchor
`PathLaws/Frozen/KH/StationaryOCYBurke/RFreeEnergyZeroTemperatureAe.lean`. Source: Separate R input to be proved: on one event for all u in the fixed compact interval, the free-energy profiles converge uniformly; R, `FE_blpp`, proof display `as_zero`. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY.R

/-- Separate R input to be proved: on one event for all u in the fixed compact interval, the free-energy profiles converge uniformly; R, `FE_blpp`, proof display `as_zero`. -/
theorem free_energy_zero_temperature_ae_provider (n : ℕ+) (α : ℝ)
    (P : Measure (Model α n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : Model α n.val => M.val i) P)
    (J : Set ℝ) (hJ : IsCompact J) (hJi : OrdConnected J) :
    ∀ᵐ M ∂P, Filter.Tendsto (fun β : PositiveReal => uniformError M β 0 J)
      zeroTemperatureLimit (𝓝 0) := by
  exact BF.free_energy_zero_temperature_ae_of_deps BF.compact_laplace n α P hB hind J hJ hJi

end PathLaws.StationaryOCY.R

end
