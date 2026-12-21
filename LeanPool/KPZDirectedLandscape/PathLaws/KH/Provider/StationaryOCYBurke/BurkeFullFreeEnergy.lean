/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.FreeEnergyLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.KH.Provider.StationaryOCYBurke.BurkeFull

/-! # Burke full free energy -/

@[expose] public section

/-! Proof provider for `PathLaws.StationaryOCY.burke_full_free_energy`, the frozen anchor
`PathLaws/Frozen/KH/StationaryOCYBurke/BurkeFullFreeEnergy.lean`. Source: The equivalent free-energy
formulation: all horizontal processes and vertical increments are jointly independent, the latter
have the scaled log-gamma law, and V = beta^(-1) log G on the same full-measure event. Z, the last
clause of `cor:Burke`, and `eq:vertical`. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY

/-- The equivalent free-energy formulation: all horizontal processes and vertical increments are
jointly independent, the latter have the scaled log-gamma law, and V = beta^(-1) log G on the same
full-measure event. Z, the last clause of `cor:Burke`, and `eq:vertical`. -/
theorem burke_full_free_energy_provider (n : ℕ+) (β : PositiveReal)
    (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : Model β n.val => M.val i) P)
    (x : DownRightPath n) :
    iIndepFun (freeEnergyOutput x) P ∧
      (∀ k, is_standard_brownian_on (horizontalInterval x k) (fun s M => horizontal M x k s) P) ∧
      (∀ i, HasLaw (fun M => V M (x.val i) i) (scaledLogGammaLaw β) P) ∧
      (∀ᵐ M ∂P, (∀ k, Continuous (horizontal M x k)) ∧
        ∀ i, 0 < G M (x.val i) i ∧ V M (x.val i) i = β.val⁻¹ * Real.log (G M (x.val i) i)) := by
  exact burke_full_free_energy_of_deps burke_full_provider n β P hB hind x

end PathLaws.StationaryOCY

end
