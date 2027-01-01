/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Sobolev.TraceSpace
public import LeanPool.SolaUnique.Frozen.Sobolev.ProblemTestSubmodule
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Provider.ExistsUniqueLiftEnergySolution

/-!
# Existence and uniqueness of the lift `u₀`

Definition `liftdef`: "Let `u₀ ∈ W^{1,p}(Ω)` be the unique energy
solution with trace `g` of `∫_Ω a(x, Du₀) · Dφ dx = ℒ(φ)` for all `φ ∈ W^{1,p}_0(Ω)`." This is
Lemma `energylem` (e1), with `F = ℒ`, under the standing assumptions and
(growth) for the Carathéodory field `a`. The conclusion includes, for every test, the
integrability of the integrand of the energy equation (it follows from `a(·, Du₀) ∈ L^{p'}` and
`Dφ ∈ Lᵖ`), so the equation is between actual integrals.
-/

@[expose] public section

open MeasureTheory

namespace PLaplace

/-- The Dirichlet energy problem with trace `g` and load `ℒ` has exactly one solution. -/
theorem existsUnique_liftEnergySolution {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ha : IsCaratheodory Ω a)
    (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (g : TraceSpace Ω hΩb hΩL p) (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ) :
    ∃! u₀ : SobolevSpace Ω p, Submodule.Quotient.mk u₀ = g ∧
      ∀ φ : ↥(Problem.dirichlet.testSubmodule Ω p),
        Integrable (fun x => dot (a x (WithLp.ofLp (u₀.grad x)))
            (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (a x (WithLp.ofLp (u₀.grad x))) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) =
          ℒ φ :=
  by exact PLaplace.Provider.existsUnique_liftEnergySolution Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha
      hgrowth g ℒ

end PLaplace

end
