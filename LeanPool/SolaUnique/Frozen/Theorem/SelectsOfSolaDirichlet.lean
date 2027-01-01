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
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesHomogeneity
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesRate
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import LeanPool.SolaUnique.Provider.SelectsOfSolaDirichlet

/-!
# Theorem `thm3`: solutions obtained as limits of approximations

Let `a` satisfy (growth)–(rate) and `a(x, 0) = 0` for a.e. `x ∈ Ω`.
Let `μ` be a finite signed measure on `Ω` and `μ_j ∈ L^∞(Ω)` with `sup_j ‖μ_j‖_{L¹(Ω)} < ∞` and
`∫_Ω φ μ_j dx → ∫_Ω φ dμ` for all `φ ∈ C^∞_c(Ω)`. Let `U_j ∈ W^{1,p}_0(Ω)` be the energy solutions
of `-div a(x, DU_j) = μ_j`. "Then `U_j` converges, in the sense of (select), to the unique
renormalized solution `u` of the homogeneous Dirichlet problem with datum `μ` given by Theorem
`thm1`. In particular, the solution obtained as limit of approximations is unique and coincides
with the renormalized solution, whatever approximation is used."

The limit is identified in the statement itself: it is the absolute renormalized solution for
`(a, μ, 0)` with trace `0` (by `thm1` and the remark after `thm2` this is the DMOP renormalized
solution when `a(x, 0) = 0`), and every other such solution equals it a.e. in `Ω`. So the
conclusion names
one a.e. class, independent of the approximating sequence.

The hypothesis `hU` states that each `U j` is the energy solution, in the sense of
`IsEnergyDirichletSolution`, for the datum `f_j dx` (the signed measure with density `f j` on
`Ω`), load `0` and trace `0`. Since `f j ∈ L^∞(Ω)` (`hf`) and `Ω` is bounded, the density is
integrable, so this signed measure is the actual `μ_j dx`. In
`hfconv` the integrands `φ μ_j` (essentially bounded, supported in the bounded `Ω`, by `hf`) and
`φ` against the
finite signed measure `μ` (bounded continuous) are integrable by the other hypotheses and the
types.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace

/-- Theorem `thm3` (SOLA for the homogeneous Dirichlet problem). -/
theorem selects_of_sola_dirichlet {n : ℕ}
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
    (ha0 : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), a x 0 = 0)
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (f : ℕ → (Fin n → ℝ) → ℝ)
    (hf : ∀ j, MemLp (f j) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfbd : ∃ M : NNReal, ∀ j,
      eLpNorm (f j) 1 (volume.restrict (Ω : Set (Fin n → ℝ))) ≤ (M : ENNReal))
    (hfconv : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
      Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), φ x * f j x) atTop
        (𝓝 (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μ)))
    (U : ℕ → SobolevSpace Ω p)
    (hU : ∀ j, IsEnergyDirichletSolution Ω hΩb hΩL p a
      ((volume.comap (Subtype.val :
        ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
          (fun x => f j (x : Fin n → ℝ))) 0 0 (U j)) :
    ∃ u : (Fin n → ℝ) → ℝ,
      IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ 0 0 u ∧
      (∀ v : (Fin n → ℝ) → ℝ,
        IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ 0 0 v →
        v =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u) ∧
      Selects Ω hΩb p hp hpn a U u :=
  by exact PLaplace.Provider.selects_of_sola_dirichlet Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha
      hgrowth hA hhom hrate ha0 μ f hf hfbd hfconv U hU

end PLaplace

end
