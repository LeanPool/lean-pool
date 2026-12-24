/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsAbsoluteRenormalizedNeumannSolution
public import LeanPool.SolaUnique.Frozen.Solution.IsNeumannBalanced
public import LeanPool.SolaUnique.Frozen.Solution.IsEnergyNeumannSolution
public import LeanPool.SolaUnique.Frozen.Solution.Selects
public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyMeasure
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesHomogeneity
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesRate
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Provider.SelectsOfWeakNeumann

/-!
# Theorem `thm3.n`: arbitrary approximations in the Neumann problem

Let `a` satisfy (growth)–(rate), `λ` a finite signed
measure on `closure Ω` and `ℒ ∈ (W^{1,p})'`. Let `λ_j` be energy measures on `closure Ω` and
`ℒ_j ∈ (W^{1,p})'` with `sup_j |λ_j|(closure Ω) < ∞`, `λ_j → λ` weakly on `closure Ω` (against
`C(closure Ω)`), `ℒ_j → ℒ` in norm and `λ_j(closure Ω) + ℒ_j(1) = 0`, and let `U_j` be the energy
solutions for `(a, λ_j, ℒ_j)` with `∫_Ω U_j = 0`. "Then `λ(closure Ω) + ℒ(1) = 0`, and `U_j`
converges, in the sense of (select), to the normalized absolute renormalized solution for
`(a, λ, ℒ)` given by Theorem `thm2`."

The limit is identified in the statement itself: it is a normalized absolute renormalized solution
for `(a, λ, ℒ)`, and every other normalized solution equals it a.e. in `Ω`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace PLaplace

/-- Theorem `thm3.n` (arbitrary approximations: the Neumann problem). -/
theorem selects_of_weak_neumann {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (hA : IsCaratheodory Ω A) (hhom : SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A)
    (hrate : SatisfiesRate Ω p hp hpn ν Λ hν hνΛ a A)
    (μ : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (μs : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
    (hμs : ∀ j, IsEnergyMeasure Problem.neumann Ω hΩb p (μs j))
    (ℒs : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (hμbd : ∃ M : NNReal, ∀ j, (μs j).totalVariation Set.univ ≤ (M : ENNReal))
    (hμconv : ∀ φ : C(↥(Problem.neumann.carrier Ω), ℝ),
      Tendsto (fun j => ∫ᵛ x, φ x ∂<•(μs j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•μ)))
    (hℒ : Tendsto ℒs atTop (𝓝 ℒ))
    (hbal : ∀ j, IsNeumannBalanced Ω hΩb p (μs j) (ℒs j))
    (U : ℕ → SobolevSpace Ω p)
    (hU : ∀ j, IsEnergyNeumannSolution Ω hΩb hΩL p a (μs j) (ℒs j) (U j))
    (hUmean : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (U j).value x = 0) :
    IsNeumannBalanced Ω hΩb p μ ℒ ∧
      ∃ u : (Fin n → ℝ) → ℝ,
        (IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ ℒ u ∧
          ∫ x in (Ω : Set (Fin n → ℝ)), u x = 0) ∧
        (∀ v : (Fin n → ℝ) → ℝ,
          IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ ℒ v ∧
            ∫ x in (Ω : Set (Fin n → ℝ)), v x = 0 →
          v =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u) ∧
        Selects Ω hΩb p hp hpn a U u :=
  by exact PLaplace.Provider.selects_of_weak_neumann Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha
      hgrowth hA hhom hrate μ ℒ μs hμs ℒs hμbd hμconv hℒ hbal U hU hUmean

end PLaplace

end
