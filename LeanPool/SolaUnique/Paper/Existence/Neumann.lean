/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsAbsoluteRenormalizedNeumannSolution
public import LeanPool.SolaUnique.Frozen.Solution.IsStrictEnergyApproximationNeumann
public import LeanPool.SolaUnique.Frozen.Solution.IsNeumannBalanced
public import LeanPool.SolaUnique.Frozen.Solution.Selects
public import LeanPool.SolaUnique.Paper.Prelim.Centered
import LeanPool.SolaUnique.Paper.Existence.Neumann.Step2

/-!
# Neumann existence (`prop:neumann`)

In the Neumann setting of Subsection `neumannsec`:
"Let `b = A + E` be a centered field with recession rate in `Ω`, let `λ` be a
finite signed measure on `closure Ω` and `ℒ ∈ (W^{1,p})'` be such that `λ(closure Ω) + ℒ(1) = 0`.
Then the zero-mean selection `u` for `(b, λ, ℒ)` of Proposition `prop:loads` is an absolute
renormalized solution for `(b, λ, ℒ)` in the Neumann problem."

The selection is the notion named in Proposition `prop:loads` (i): every strict
energy approximation of `(λ, ℒ)` for the field `b` (Definition `strictdef`) converges to `u` in the
sense of (eq:loads-conv), which is the frozen `Selects`. The project has no statement of
`prop:loads` yet, so the notion is defined here (`IsNeumannLoadSelection`). Zero mean is not
part of it: by Proposition `prop:loads` (i) the selection has zero mean, and the conclusion is
stated for every function with the selection property, which is the stronger statement.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

/-- Proposition `prop:loads` (i), Neumann problem: `u` is the selection for
`(b, λ, ℒ)`, i.e. every strict energy approximation of `(λ, ℒ)` for the field `b` selects `u` in
the sense of (eq:loads-conv), along the whole sequence. -/
def IsNeumannLoadSelection {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μ : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ) (u : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (μs : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
    (ℒs : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ) (U : ℕ → SobolevSpace Ω p),
    IsStrictEnergyApproximationNeumann Ω hΩb hΩL p b μ ℒ μs ℒs U →
      Selects Ω hΩb p hp hpn b U u

end PLaplace.Paper

end

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `prop:neumann`: for a centered field with recession rate and balanced
Neumann data, the selection of Proposition `prop:loads` is an absolute renormalized solution. -/
theorem prop_neumann {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (_hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (μ : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (_hbal : IsNeumannBalanced Ω hΩb p μ ℒ)
    (u : (Fin n → ℝ) → ℝ) (_hu : IsNeumannLoadSelection Ω hΩb hΩL p hp hpn b μ ℒ u) :
    IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ ℒ u := by
  classical
  by_cases hℒ : ℒ = 0
  · subst ℒ
    have hμ : μ Set.univ = 0 := by
      simpa only [IsNeumannBalanced, zero_apply, add_zero] using _hbal
    exact (prop_neumann.step1 Ω hΩb _hΩc hΩL p hp hpn b _hb μ hμ u _hu).2.2
  · have ⟨ν, Λ, _, _, hstruct, _⟩ := _hb
    obtain ⟨_, _, hStep⟩ := prop_neumann.step2 Ω hΩb _hΩc hΩL p hp hpn ν
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hAbs⟩ :=
      hStep b _hb Λ hstruct μ ℒ _hbal u _hu
    exact hAbs

end PLaplace.Paper

end
