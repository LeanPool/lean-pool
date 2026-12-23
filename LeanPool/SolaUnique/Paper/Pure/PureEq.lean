/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.SatisfiesEnergyEquation
public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyMeasure
public import LeanPool.SolaUnique.Paper.Intro.Datasol.SignedData
public import LeanPool.SolaUnique.Paper.Prelim.Centered

/-!
# Energy solutions with pure measure data (`eq:pure-eq`)

Section 5: energy solutions to
`∫_Ω b(x, DU) · Dφ dx = ⟨λ, φ⟩` for all `φ ∈ V` (display (eq:pure-eq)), without load.
"In the Dirichlet problem `λ` is an energy measure on `Ω` and `Tr U = g ∈ T_g`; in the Neumann
problem `λ` is an energy measure on `closure Ω` with `λ(closure Ω) = 0`, and `∫_Ω U dx = 0`."

* The field `b` is the centered field of Section 5 (`IsCenteredField`, Definition `def:centered`),
  a hypothesis.
* `λ` is an energy measure on `𝓜` (hypothesis), and in the Neumann problem `λ(closure Ω) = 0`
  (hypothesis; on the subtype `↥(closure Ω)` this is `λ univ = 0`).
* The equation is the frozen `SatisfiesEnergyEquation` with field `b` and load `0`; its pairing
  `⟨λ, ·⟩` is the unique extension `IsEnergyPairing`.
* `g` is the prescribed trace of `SignedData` (`PrescribedTrace`): an element of `T_g` in the
  Dirichlet problem, nothing in the Neumann problem.
* The side condition is `Tr U = g` (Dirichlet) or `∫_Ω U dx = 0` (Neumann); the latter integrates
  the `Lᵖ` class of the value of `U` over the bounded `Ω`, which is integrable.

The recalled identity "the pairing is `∫_𝓜 φ̃ dλ` when `φ` is bounded" is
Lemma `energylem-measure`, a fact and not part of the notion.
-/

@[expose] public section

open MeasureTheory

namespace PLaplace.Paper

/-- `eq:pure-eq`: `U ∈ W^{1,p}(Ω)` is an energy solution of (eq:pure-eq)
for the centered field `b` and the energy measure `λ` (balanced in the Neumann problem): it
satisfies `∫_Ω b(x, DU) · Dφ dx = ⟨λ, φ⟩` for all `φ ∈ V`, with `Tr U = g` in the Dirichlet
problem and `∫_Ω U dx = 0` in the Neumann problem. -/
def IsPureEnergySolution {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (_hb : IsCenteredField Ω p hp hpn b)
    (μ : SignedMeasure ↥(P.carrier Ω)) (_hμ : IsEnergyMeasure P Ω hΩb p μ)
    (_hbal : P = Problem.neumann → μ Set.univ = 0)
    (g : PrescribedTrace P Ω hΩb hΩL p) (U : SobolevSpace Ω p) : Prop :=
  SatisfiesEnergyEquation P Ω hΩb hΩL p b μ 0 U ∧
    match P, g with
    | .dirichlet, g => Submodule.Quotient.mk U = g
    | .neumann, _ => ∫ x in (Ω : Set (Fin n → ℝ)), U.value x = 0

end PLaplace.Paper

end
