/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.SatisfiesEnergyEquation
public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyMeasure
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth

/-!
# Energy solutions for a general field with a load (`eq:pure-eq#with-load`)

In the paper: "with `B(·)` being a Carathéodory vector field satisfying (growth),
`λ` an energy measure on `𝓜` and `ℒ ∈ V'`, by an energy solution for `(B, λ, ℒ)` we mean a function
`U ∈ W^{1,p}(Ω)` satisfying (energy-sol) with `B(·)` in place of `a(·)`; Lemma `energylem` applies
to such solutions."

The display (energy-sol) is the equation alone; the trace condition
"with `Tr U = g` in the Dirichlet problem" is stated outside it, and the lemmas of Section 5 that
use this notion impose the trace or the mean separately (e.g. Lemma `stablem`). So the notion is the
frozen `SatisfiesEnergyEquation` for the field `B`. The field is Carathéodory with (growth) for the
constants `ν, Λ` of (growth), and `λ` is an energy measure; these are hypotheses. The Neumann
balance condition is a consequence of the equation, not a hypothesis. The well-posedness
(Lemma `energylem`) is a separate fact.
-/

@[expose] public section

open MeasureTheory

namespace PLaplace.Paper

/-- `eq:pure-eq#with-load`: `U ∈ W^{1,p}(Ω)` is an energy solution for
`(B, λ, ℒ)`: `∫_Ω B(x, DU) · Dφ dx = ⟨λ, φ⟩ + ℒ(φ)` for all `φ ∈ V`, for a Carathéodory field `B`
satisfying (growth) and an energy measure `λ` on `𝓜`. -/
def IsEnergySolutionFor {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (_hB : IsCaratheodory Ω B) (_hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    (μ : SignedMeasure ↥(P.carrier Ω)) (_hμ : IsEnergyMeasure P Ω hΩb p μ)
    (ℒ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (U : SobolevSpace Ω p) : Prop :=
  SatisfiesEnergyEquation P Ω hΩb hΩL p B μ ℒ U

end PLaplace.Paper

end
