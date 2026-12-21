/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.Wiring02
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.ProcessIndependence

/-! # Burke full -/

@[expose] public section

/-! Proof provider for `PathLaws.StationaryOCY.burke_full`, the frozen anchor
`PathLaws/Frozen/KH/StationaryOCYBurke/BurkeFull.lean`. Source: All n+1 horizontal processes and all n vertical ratios are jointly mutually independent; each horizontal is standard Brownian on its printed interval, and every ratio has shape beta^(-1), rate beta^(-2). Z, `cor:Burke`, `eq:gamma-law`, including the continuous-path conclusion. The continuous paths for all levels are asserted on one common event. No restriction to positive horizontal lengths is imposed. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY

/-- All n+1 horizontal processes and all n vertical ratios are jointly mutually independent; each horizontal is standard Brownian on its printed interval, and every ratio has shape beta^(-1), rate beta^(-2). Z, `cor:Burke`, `eq:gamma-law`, including the continuous-path conclusion. The continuous paths for all levels are asserted on one common event. No restriction to positive horizontal lengths is imposed. -/
theorem burke_full_provider (n : ℕ+) (β : PositiveReal)
    (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : Model β n.val => M.val i) P)
    (x : DownRightPath n) :
    iIndepFun (pathOutput x) P ∧
      (∀ k, is_standard_brownian_on (horizontalInterval x k) (fun s M => horizontal M x k s) P) ∧
      (∀ i, HasLaw (fun M => G M (x.val i) i) (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹) P) ∧
      (∀ᵐ M ∂P, ∀ k, Continuous (horizontal M x k)) := by
  exact BF.burke_full_of_deps BF.corner_product_law n β P hB hind x

end PathLaws.StationaryOCY

end
