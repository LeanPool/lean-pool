/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsAbsoluteRenormalizedDirichletSolution
public import LeanPool.SolaUnique.Frozen.Solution.IsLiftedSolution
public import LeanPool.SolaUnique.Frozen.Solution.IsStrictEnergyApproximationDirichlet
public import LeanPool.SolaUnique.Frozen.Solution.Selects
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesHomogeneity
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesRate
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import LeanPool.SolaUnique.Provider.AbsoluteRenormalizedDirichletWellPosed

/-!
# Theorem `thm1`: the signed Dirichlet problem

Let `a` satisfy (growth)–(rate). For every finite signed measure `μ` on
`Ω`, every `g` in the trace space and every `ℒ ∈ (W^{1,p}_0)'`:

1. there exists a unique absolute renormalized solution for `(a, μ, ℒ)` with trace `g`
   (uniqueness of an a.e. class);
2. the absolute renormalized solutions with trace `g` are exactly the lifted solutions;
3. every strict energy approximation selects this solution;
4. such approximations exist: smooth densities with compact support in `Ω`, converging strictly to
   `μ`, with `g` and `ℒ` kept fixed, together with their energy solutions.

The standing assumptions are explicit binders: `Ω` a bounded connected open set
with Lipschitz boundary, `2 < p < n`, `0 < ν < Λ`. The principal field `A` of (hom)–(rate) is a
binder. All five parts share the one witness `u`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace

/-- Theorem `thm1` (signed Dirichlet problem). -/
theorem absoluteRenormalized_dirichlet_wellPosed {n : ℕ}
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
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) (g : TraceSpace Ω hΩb hΩL p)
    (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ) :
    ∃ u : (Fin n → ℝ) → ℝ,
      IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ ℒ g u ∧
      (∀ v : (Fin n → ℝ) → ℝ,
        IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ ℒ g v →
        v =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u) ∧
      (∀ v : (Fin n → ℝ) → ℝ,
        IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ ℒ g v ↔
        IsLiftedSolution Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth g ℒ μ v) ∧
      (∀ (μs : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
        (ℒs : ℕ → ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
        (gs : ℕ → TraceSpace Ω hΩb hΩL p) (U : ℕ → SobolevSpace Ω p),
        IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p a μ ℒ g μs ℒs gs U →
        Selects Ω hΩb p hp hpn a U u) ∧
      ∃ (f : ℕ → (Fin n → ℝ) → ℝ) (U : ℕ → SobolevSpace Ω p),
        (∀ j, ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧
          tsupport (f j) ⊆ (Ω : Set (Fin n → ℝ))) ∧
        IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p a μ ℒ g
          (fun j => (volume.comap
            (Subtype.val : ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
              (fun x => f j x))
          (fun _ => ℒ) (fun _ => g) U :=
  by exact PLaplace.Provider.absoluteRenormalized_dirichlet_wellPosed Ω hΩb hΩc hΩL p hp hpn ν Λ hν
      hνΛ a A ha hgrowth hA hhom hrate μ g ℒ

end PLaplace

end
