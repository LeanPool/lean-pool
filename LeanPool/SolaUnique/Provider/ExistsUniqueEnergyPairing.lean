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
import LeanPool.SolaUnique.Paper.Intro.Ssol.ExtendPairing

/-!
# Provider for `PLaplace.existsUnique_energyPairing`

The continuous energy pairing is the unique extension of the action on smooth tests.
-/

public section

open MeasureTheory

namespace PLaplace.Provider

/-- An energy measure has exactly one continuous extension `⟨μ, ·⟩ ∈ V'`. -/
theorem existsUnique_energyPairing {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (μ : SignedMeasure ↥(P.carrier Ω)) (hμ : IsEnergyMeasure P Ω hΩb p μ) :
    ∃! L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ, IsEnergyPairing P Ω hΩb hΩL p μ L :=
  Paper.ssol.extend_pairing P Ω hΩb hΩc hΩL p hp hpn μ hμ

end PLaplace.Provider

end
