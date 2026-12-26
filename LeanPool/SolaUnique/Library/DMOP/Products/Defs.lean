/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.Predicates.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Definition of the product formulation of DMOP solutions

`IsProduct` specifies the product testing identity for DMOP solutions.

* `IsProduct` (DMOP Definition 2.25): compatible truncation representatives, the gradient
  moments, and the product identity against every bounded continuous `W^{1,r}(Ω)` factor `φ`,
  `r > n`, and every Lipschitz `h` constant on `[M, ∞)` and on `(-∞, -M]`, with the standing
  parameters `hn Ω hΩ p hp` and the measure triple as arguments.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace PLaplace.DMOP

/-- `(u, G, U)` is a renormalized solution in the product formulation of DMOP Definition 2.25
(spec `IsProduct`): compatible truncation representatives, the gradient moments, and for every
`r > n`, every bounded continuous `φ ∈ W^{1,r}(Ω)` with gradient `Gφ`, every Lipschitz `h`
constant on `[M, ∞)` and on `(-∞, -M]`, `M > 0`, with `h(u) φ ∈ W^{1,p}_0(Ω)`, the integrands are
integrable and
`∫ h'(u) φ a(x,G)·G + ∫ h(u) a(x,G)·Dφ = ∫ h(T_M U) φ dμd + h(M) ∫ φ dμp - h(-M) ∫ φ dμm`. -/
def IsProduct {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)) (U : (Fin n → ℝ) → EReal) : Prop :=
  TruncationRep hn Ω hΩ p hp u G U ∧
    (∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
      MemLp (fun x => len (G x) ^ (p - 1)) (ENNReal.ofReal q)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
    ∀ (r : ℝ) (hr : (n : ℝ) < r) (φ : (Fin n → ℝ) → ℝ) (Gφ : (Fin n → ℝ) → (Fin n → ℝ))
      (h : ℝ → ℝ) (M : ℝ), 0 < M →
      MemSobolev Ω r
        (by have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
            linarith) φ Gφ →
      MemLp φ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) → ContinuousOn φ (Ω : Set (Fin n → ℝ)) →
      (∃ L : ℝ≥0, LipschitzWith L h) → (∀ t : ℝ, M ≤ t → h t = h M) →
      (∀ t : ℝ, t ≤ -M → h t = h (-M)) →
      (∃ w ∈ zeroTraceSubspace Ω p,
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => h (u x) * φ x)) →
      Integrable (fun x => deriv h (u x) * φ x * dot (a x (G x)) (G x))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        Integrable (fun x => h (u x) * dot (a x (G x)) (Gφ x))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        μd.Integrable (fun x => h ((max ((-M : ℝ) : EReal)
          (min (M : EReal) (U (x : Fin n → ℝ)))).toReal) * φ x) ∧
        Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => φ x)
          (μp : Measure ↥(Problem.dirichlet.carrier Ω)) ∧
        Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => φ x)
          (μm : Measure ↥(Problem.dirichlet.carrier Ω)) ∧
        (∫ x in (Ω : Set (Fin n → ℝ)), deriv h (u x) * φ x * dot (a x (G x)) (G x)) +
            ∫ x in (Ω : Set (Fin n → ℝ)), h (u x) * dot (a x (G x)) (Gφ x) =
          (∫ᵛ x, h ((max ((-M : ℝ) : EReal) (min (M : EReal) (U (x : Fin n → ℝ)))).toReal) *
              φ x ∂<•μd) +
            h M * (∫ x, φ (x : Fin n → ℝ) ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω))) -
            h (-M) * ∫ x, φ (x : Fin n → ℝ) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω))

end PLaplace.DMOP

end
