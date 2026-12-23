/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsAbsoluteRenormalizedDirichletSolution
public import LeanPool.SolaUnique.Frozen.Solution.IsEnergyDirichletSolution
public import LeanPool.SolaUnique.Frozen.Solution.Selects
public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyMeasure
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesHomogeneity
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesRate
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import LeanPool.SolaUnique.Provider.SelectsOfVagueDirichlet

/-!
# Theorem `thm3.d`: arbitrary approximations with traces and loads

Let `a` satisfy (growth)–(rate), `μ` a finite signed
measure on `Ω`, `ℒ ∈ (W^{1,p}_0)'` and `g` in the trace space. Let `λ_j` be energy measures on `Ω`,
`ℒ_j ∈ (W^{1,p}_0)'` and `g_j` traces with `sup_j |λ_j|(Ω) < ∞`, `λ_j → μ` vaguely on `Ω`
(against `C_c(Ω)`), `ℒ_j → ℒ` and `g_j → g` in norm, and let `U_j` be the energy solutions for
`(a, λ_j, ℒ_j)` with `Tr U_j = g_j`. "Then `U_j` converges, in the sense of (select), to the unique
absolute renormalized solution for `(a, μ, ℒ)` with trace `g` given by Theorem `thm1`."

The limit is identified in the statement itself: it is an absolute renormalized solution for
`(a, μ, ℒ)` with trace `g`, and every other such solution equals it a.e. in `Ω`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped CompactlySupported

namespace PLaplace

/-- Theorem `thm3.d` (arbitrary approximations: traces and loads). -/
theorem selects_of_vague_dirichlet {n : ℕ}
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
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ) (g : TraceSpace Ω hΩb hΩL p)
    (μs : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hμs : ∀ j, IsEnergyMeasure Problem.dirichlet Ω hΩb p (μs j))
    (ℒs : ℕ → ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
    (gs : ℕ → TraceSpace Ω hΩb hΩL p)
    (hμbd : ∃ M : NNReal, ∀ j, (μs j).totalVariation Set.univ ≤ (M : ENNReal))
    (hμconv : ∀ φ : C_c(↥(Problem.dirichlet.carrier Ω), ℝ),
      Tendsto (fun j => ∫ᵛ x, φ x ∂<•(μs j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•μ)))
    (hℒ : Tendsto ℒs atTop (𝓝 ℒ)) (hg : Tendsto gs atTop (𝓝 g))
    (U : ℕ → SobolevSpace Ω p)
    (hU : ∀ j, IsEnergyDirichletSolution Ω hΩb hΩL p a (μs j) (ℒs j) (gs j) (U j)) :
    ∃ u : (Fin n → ℝ) → ℝ,
      IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ ℒ g u ∧
      (∀ v : (Fin n → ℝ) → ℝ,
        IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ ℒ g v →
        v =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u) ∧
      Selects Ω hΩb p hp hpn a U u :=
  by exact PLaplace.Provider.selects_of_vague_dirichlet Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha
      hgrowth hA hhom hrate μ ℒ g μs hμs ℒs gs hμbd hμconv hℒ hg U hU

end PLaplace

end
