/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.ZeroTemperature.Burke
public import LeanPool.KPZDirectedLandscape.PathLaws.KH.Provider.StationaryOCYBurke.BurkeFullFreeEnergy
public import LeanPool.KPZDirectedLandscape.PathLaws.KH.Provider.StationaryOCYBurke.RShiftedFreeEnergyZeroTemperature

/-! # Blpp burke -/

@[expose] public section

/-! Proof provider for `PathLaws.StationaryOCY.blpp_burke`, the frozen anchor
`PathLaws/Frozen/KH/StationaryOCYBurke/BlppBurke.lean`. Source: The n+1 horizontal LPP processes and n vertical increments are mutually independent; the horizontals are standard Brownian on their parameter intervals, and each negative vertical increment is Exp(1). Z, `cor:BLPP-Burke`, including the continuous-path conclusion of its proof. The formula for L and the closed simplex are exactly Z's definitions. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY

/-- The n+1 horizontal LPP processes and n vertical increments are mutually independent; the horizontals are standard Brownian on their parameter intervals, and each negative vertical increment is Exp(1). Z, `cor:BLPP-Burke`, including the continuous-path conclusion of its proof. The formula for L and the closed simplex are exactly Z's definitions. -/
theorem blpp_burke_provider (n : ℕ+)
    (P : Measure (LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : LastPassageModel n.val => M.val i) P)
    (x : DownRightPath n) :
    iIndepFun (lppOutput x) P ∧
      (∀ k, is_standard_brownian_on (horizontalInterval x k)
        (fun s M => horizontalAlong (fun k u => L M u k) x k s) P) ∧
      (∀ i, HasLaw (fun M => -lppVertical M (x.val i) i) (expMeasure 1) P) ∧
      (∀ᵐ M ∂P, ∀ k, Continuous (horizontalAlong (fun k u => L M u k) x k)) := by
  exact blpp_burke_of_deps
    burke_full_free_energy_provider R.shifted_free_energy_zero_temperature_provider
    n P hB hind x

end PathLaws.StationaryOCY

end
