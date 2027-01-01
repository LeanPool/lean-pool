/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsAbsoluteRenormalizedNeumannSolution
public import LeanPool.SolaUnique.Frozen.Solution.IsNeumannBalanced
public import LeanPool.SolaUnique.Frozen.Solution.IsStrictEnergyApproximationNeumann
public import LeanPool.SolaUnique.Frozen.Solution.Selects
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesHomogeneity
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesRate
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import LeanPool.SolaUnique.Provider.AbsoluteRenormalizedNeumannWellPosed

/-!
# Theorem `thm2`: the signed Neumann problem

Let `a` satisfy (growth)–(rate). For a finite signed measure `λ` on
`closure Ω` and `ℒ ∈ (W^{1,p})'`:

1. an absolute renormalized solution exists if and only if `λ(closure Ω) + ℒ(1) = 0`;
2. "In this case there exists exactly one normalized solution, and all solutions are its
   translates by constants": a normalized solution `u` (`∫_Ω u = 0`) exists, it is unique
   among normalized solutions, and the solutions are exactly the functions equal a.e. in `Ω` to
   `u + c` for a constant `c` (both inclusions; the paper proves the converse inclusion in Lemma
   `lem:tail` and states it in the proof of Theorem `thm2`);
3. every strict energy approximation selects the normalized solution;
4. such approximations exist: smooth densities with compact support in `Ω`, converging strictly to
   `λ` on `closure Ω`, with `ℒ` kept fixed, together with their normalized energy solutions.

`∫_Ω u` is the integral of a function that (R1) puts in `W^{1,1}(Ω)` (the window `1 ≤ s < s*`
contains `s = 1`), so it is an actual integral under the solution predicate it is conjoined with.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace

/-- Theorem `thm2` (signed Neumann problem). -/
theorem absoluteRenormalized_neumann_wellPosed {n : ℕ}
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
    (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ) :
    ((∃ u : (Fin n → ℝ) → ℝ,
        IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ ℒ u) ↔
        IsNeumannBalanced Ω hΩb p μ ℒ) ∧
      (IsNeumannBalanced Ω hΩb p μ ℒ →
        ∃ u : (Fin n → ℝ) → ℝ,
          (IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ ℒ u ∧
            ∫ x in (Ω : Set (Fin n → ℝ)), u x = 0) ∧
          (∀ v : (Fin n → ℝ) → ℝ,
            IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ ℒ v ∧
              ∫ x in (Ω : Set (Fin n → ℝ)), v x = 0 →
            v =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u) ∧
          (∀ v : (Fin n → ℝ) → ℝ,
            IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ ℒ v ↔
            ∃ c : ℝ, v =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => u x + c) ∧
          (∀ (μs : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
            (ℒs : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
            (U : ℕ → SobolevSpace Ω p),
            IsStrictEnergyApproximationNeumann Ω hΩb hΩL p a μ ℒ μs ℒs U →
            Selects Ω hΩb p hp hpn a U u) ∧
          ∃ (f : ℕ → (Fin n → ℝ) → ℝ) (U : ℕ → SobolevSpace Ω p),
            (∀ j, ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧
              tsupport (f j) ⊆ (Ω : Set (Fin n → ℝ))) ∧
            IsStrictEnergyApproximationNeumann Ω hΩb hΩL p a μ ℒ
              (fun j => (volume.comap
                (Subtype.val : ↥(Problem.neumann.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
                  (fun x => f j x))
              (fun _ => ℒ) U) :=
  by exact PLaplace.Provider.absoluteRenormalized_neumann_wellPosed Ω hΩb hΩc hΩL p hp hpn ν Λ hν
      hνΛ a A ha hgrowth hA hhom hrate μ ℒ

end PLaplace

end
