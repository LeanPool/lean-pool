/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsEnergyDirichletSolution
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesHomogeneity
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesRate
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Approximations and approximate solutions (`def:lsa#approx-data`)

Definition `def:lsa`, in the setting of Section 10.1
(`a` satisfies (growth)–(rate) and (eq:a0), homogeneous Dirichlet problem).
"Let `μ` be a finite signed Radon measure on `Ω`. A sequence `{μ_j} ⊂ L^{(p*)'}(Ω)` is an
approximation of `μ` if
(H1) `sup_j ‖μ_j‖_{L¹(Ω)} < ∞`;
(H2) `∫_Ω φ μ_j dx → ∫_Ω φ dμ` for every `φ ∈ C_c^∞(Ω)`.
The corresponding approximate solutions are the energy solutions `U_j ∈ W^{1,p}_0(Ω)` for
`(a, μ_j dx, 0)`, i.e. `∫_Ω a(x, DU_j) · Dφ dx = ∫_Ω φ μ_j dx` for all `φ ∈ W^{1,p}_0(Ω)`."

The paper defines two terms here, so there are two definitions:

* `IsSolaApproximation`: the densities `f j` lie in `L^{(p*)'}(Ω)` with `p* = np/(n − p)`
  and satisfy (H1) and (H2). (H1) and (H2) are written as in the frozen theorem `thm3`
  (`selects_of_sola_dirichlet`). The integrals in (H2) are genuine: `φ f_j` is integrable since
  `f_j ∈ L^{(p*)'}(Ω) ⊆ L¹(Ω)` on the bounded `Ω`, and a bounded continuous `φ` is integrable for
  the finite signed measure `μ`.
* `IsSolaApproximateSolutions`: each `U j` is the energy solution, in the frozen sense
  `IsEnergyDirichletSolution`, for the datum `μ_j dx` (the signed measure with density `f j` on
  `Ω`), load `0` and trace `0` (trace `0` is `U_j ∈ W^{1,p}_0(Ω)`), as in the frozen `thm3`. The
  standing assumptions on `a` and the approximation property of `f` are
  hypotheses. Since `f j ∈ L¹(Ω)`, the measure `μ_j dx` is the actual one, and by the remark after
  the definition it is an energy measure (a fact proved elsewhere).

A `SignedMeasure` on `↥Ω` is finite, and finite Borel measures on `Ω ⊆ ℝⁿ` are Radon.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Paper

/-- `def:lsa#approx-data`: the densities `f j ∈ L^{(p*)'}(Ω)` form an
approximation of the finite signed measure `μ` on `Ω`: (H1) `sup_j ‖f j‖_{L¹(Ω)} < ∞` and
(H2) `∫_Ω φ f_j dx → ∫_Ω φ dμ` for every `φ ∈ C_c^∞(Ω)`. -/
def IsSolaApproximation {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (_hp : 2 < p) (_hpn : p < n)
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) (f : ℕ → (Fin n → ℝ) → ℝ) : Prop :=
  (∀ j, MemLp (f j)
      (ENNReal.ofReal (((n : ℝ) * p / ((n : ℝ) - p)) / ((n : ℝ) * p / ((n : ℝ) - p) - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
    -- (H1)
    (∃ M : NNReal, ∀ j,
      eLpNorm (f j) 1 (volume.restrict (Ω : Set (Fin n → ℝ))) ≤ (M : ENNReal)) ∧
    -- (H2)
    ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
      Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), φ x * f j x) atTop
        (𝓝 (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μ))

/-- `def:lsa#approx-data`: `U` are the approximate solutions corresponding
to the approximation `f` of `μ`: each `U j ∈ W^{1,p}_0(Ω)` is the energy solution for
`(a, f_j dx, 0)`, i.e. `∫_Ω a(x, DU_j) · Dφ dx = ∫_Ω φ f_j dx` for all `φ ∈ W^{1,p}_0(Ω)`. -/
def IsSolaApproximateSolutions {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (_ha : IsCaratheodory Ω a) (_hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (_hA : IsCaratheodory Ω A) (_hhom : SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A)
    (_hrate : SatisfiesRate Ω p hp hpn ν Λ hν hνΛ a A)
    (_ha0 : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), a x 0 = 0)
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) (f : ℕ → (Fin n → ℝ) → ℝ)
    (_hf : IsSolaApproximation Ω p hp hpn μ f) (U : ℕ → SobolevSpace Ω p) : Prop :=
  ∀ j, IsEnergyDirichletSolution Ω hΩb hΩL p a
    ((volume.comap (Subtype.val :
      ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
        (fun x => f j (x : Fin n → ℝ))) 0 0 (U j)

end PLaplace.Paper

end
