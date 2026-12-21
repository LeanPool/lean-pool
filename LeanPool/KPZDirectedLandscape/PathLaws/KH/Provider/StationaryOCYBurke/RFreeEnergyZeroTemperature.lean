/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.ZeroTemperature.MomentLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.ZeroTemperature.Wiring
public import LeanPool.KPZDirectedLandscape.PathLaws.KH.Provider.StationaryOCYBurke.RFreeEnergyZeroTemperatureAe

/-! # R free energy zero temperature -/

@[expose] public section

/-! Proof provider for `PathLaws.StationaryOCY.R.free_energy_zero_temperature`, the frozen anchor
`PathLaws/Frozen/KH/StationaryOCYBurke/RFreeEnergyZeroTemperature.lean`. Source: Separate R input to be proved: compact-uniform convergence of F_u^(alpha,beta) to L_u^alpha in every finite positive moment; R, `FE_blpp`, `unif_Lp0`. The terminal strength alpha is arbitrary real. For each beta, measurability and finiteness of the displayed moment are conclusions. No bound or convergence premise is added. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY.R

/-- Separate R input to be proved: compact-uniform convergence of F_u^(alpha,beta) to L_u^alpha in every finite positive moment; R, `FE_blpp`, `unif_Lp0`. The terminal strength alpha is arbitrary real. For each beta, measurability and finiteness of the displayed moment are conclusions. No bound or convergence premise is added. -/
theorem free_energy_zero_temperature_provider (n : ℕ+) (α : ℝ)
    (P : Measure (Model α n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : Model α n.val => M.val i) P)
    (J : Set ℝ) (hJ : IsCompact J) (hJi : OrdConnected J) (p : ℝ) (hp : 0 < p) :
    (∀ β : PositiveReal,
      AEMeasurable (fun M => uniformError M β 0 J ^ p) P ∧
        (∫⁻ M, uniformError M β 0 J ^ p ∂P) < ∞) ∧
      Filter.Tendsto (fun β : PositiveReal => ∫⁻ M, uniformError M β 0 J ^ p ∂P)
        zeroTemperatureLimit (𝓝 0) := by
  exact free_energy_zero_temperature_of_deps
    BF.temperature_uniform_bound BF.zero_temperature_measurability
    free_energy_zero_temperature_ae_provider n α P hB hind J hJ hJi p hp

end PathLaws.StationaryOCY.R

end
