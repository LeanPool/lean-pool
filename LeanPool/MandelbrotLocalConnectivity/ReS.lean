/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ReR

/-!
# The end of Part B, XIX

Constructing `PartB'` from `Deliver` and the data of ReI–ReR.

`Pce` for the pieces of the example `Toy.exists_side`; `Nst` and `Stp` for round disks; `Lv` and
`Lm` for the identity and one parameter.
-/

public section

open Set Filter Topology Metric Complex
open MLC.Cusp MLC.PBw

noncomputable section
namespace MLC.Re
open MLC.HC MLC.FinOrb MLC.Rd MLC.Gehr
open MLC.Btt (Rb)
open NoWanderingDomains

/-- **the final step of Part B**: only `Deliver` is left -/
theorem partB'_of_deliver (hD : Deliver) : PartB' := partB'_of end_holds hD

variable {c : ℂ} {n : ℕ → ℕ} {l b : ℕ} {Q : Cmb} {r Λ R C δ₀ : ℝ}

end MLC.Re
