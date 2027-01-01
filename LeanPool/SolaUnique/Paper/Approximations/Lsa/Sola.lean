/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Approximations.Lsa.ApproxData

/-!
# Solutions obtained as limits of approximations (`def:lsa#sola`)

Definition `def:lsa`, in the setting of Section 10.1 (`a` satisfies
(growth)–(rate) and (eq:a0)): "A function `u ∈ L¹(Ω)` is a Solution Obtained as Limit of
Approximations (SOLA) of `−div a(x, Du) = μ` in `Ω`, `u = 0` on `∂Ω` (eq:sola-pb), if there
exists an approximation of `μ` such that a subsequence of the approximate solutions converges to
`u` in `L¹(Ω)`."

* `u ∈ L¹(Ω)`: `MemLp u 1` on `Ω` (which includes a.e. strong measurability, i.e. Lebesgue
  measurability).
* "an approximation of `μ`" and "the approximate solutions": `IsSolaApproximation` and
  `IsSolaApproximateSolutions` (`def:lsa#approx-data`). The approximate solutions are
  existentially quantified; they are unique (Lemma `energylem`), so this does not
  choose among several.
* "a subsequence converges to `u` in `L¹(Ω)`": a strictly increasing `ψ : ℕ → ℕ` with
  `‖U_{ψ k} − u‖_{L¹(Ω)} → 0`. The values of `U_j` are their `Lᵖ` classes, inside a seminorm.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

/-- `def:lsa#sola`: `u ∈ L¹(Ω)` is a SOLA of
`−div a(x, Du) = μ` in `Ω`, `u = 0` on `∂Ω`: there exist an approximation `f` of `μ`, with
approximate solutions `U`, and a subsequence `U_{ψ k}` converging to `u` in `L¹(Ω)`. -/
def IsSola {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (hA : IsCaratheodory Ω A) (hhom : SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A)
    (hrate : SatisfiesRate Ω p hp hpn ν Λ hν hνΛ a A)
    (ha0 : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), a x 0 = 0)
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) (u : (Fin n → ℝ) → ℝ) : Prop :=
  MemLp u 1 (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
    ∃ (f : ℕ → (Fin n → ℝ) → ℝ) (hf : IsSolaApproximation Ω p hp hpn μ f)
      (U : ℕ → SobolevSpace Ω p),
      IsSolaApproximateSolutions Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a A ha hgrowth hA hhom hrate ha0
        μ f hf U ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Tendsto (fun k => eLpNorm (fun x => (U (ψ k)).value x - u x) 1
          (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0)

end PLaplace.Paper

end
