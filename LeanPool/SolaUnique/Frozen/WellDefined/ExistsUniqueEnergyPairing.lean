/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyMeasure
public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyPairing
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Provider.ExistsUniqueEnergyPairing

/-!
# Existence and uniqueness of the pairing `⟨λ, ·⟩`

In the paper: "In this case `λ` extends to an element of `V'`". The extension is
unique because the smooth tests are dense in `V` (in the Neumann problem this uses the Lipschitz
boundary). The hypotheses are the standing assumptions of Section 1.2 and the energy bound.
-/

@[expose] public section

open MeasureTheory

namespace PLaplace

/-- An energy measure has exactly one continuous extension `⟨μ, ·⟩ ∈ V'`. -/
theorem existsUnique_energyPairing {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (μ : SignedMeasure ↥(P.carrier Ω)) (hμ : IsEnergyMeasure P Ω hΩb p μ) :
    ∃! L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ, IsEnergyPairing P Ω hΩb hΩL p μ L :=
  by exact PLaplace.Provider.existsUnique_energyPairing P Ω hΩb hΩc hΩL p hp hpn μ hμ

end PLaplace

end
