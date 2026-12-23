/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Existence.DU
public import LeanPool.SolaUnique.Frozen.Sobolev.TraceSpace
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import LeanPool.SolaUnique.Paper.Existence.Bdry.Trace
public import LeanPool.SolaUnique.Paper.Existence.Bdry.Comparison

/-!
# The boundary action (`lem:bdry`)

In the Dirichlet setting of Subsection
`dirichletsec` and with the data fixed before (eq:DU): the
representative `G_ℒ` of (eq:GL), an energy measure `α` on `Ω` and an energy solution `U` for
`(a, α, ℒ)`. The boundary action `D_U(φ)` is the relation `IsBoundaryAction … φ hφ d`
("`d = D_U(φ)`") of `eq:DU`; both clauses are stated for every value the relation admits.

* (bd1) `D_U(φ) = 0` for every `φ ∈ W^{1,p}_0(Ω) ∩ L^∞(Ω)`; therefore `D_U(φ₁) = D_U(φ₂)` whenever
  `φ₁, φ₂ ∈ W^{1,p}(Ω) ∩ L^∞(Ω)` have the same trace.
* (bd2) For every energy measure `β` on `Ω` and every energy solution `W` for `(a, β, ℒ)` with
  `Tr W = Tr U`: `|D_U(φ) − D_W(φ)| ≤ ‖φ‖_{L^∞(Ω)} |α − β|(Ω)` for every
  `φ ∈ W^{1,p}(Ω) ∩ L^∞(Ω)`.
-/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `lem:bdry`: (bd1) the boundary action vanishes on bounded zero-trace
tests, so it depends only on the trace; (bd2) the comparison with the boundary action of an energy
solution with the same trace. -/
theorem lem_bdry {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
    (Gℒ : (Fin n → ℝ) → (Fin n → ℝ))
    (hGℒ : MemLp Gℒ (ENNReal.ofReal (conjExponent n p hp hpn))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hGℒeq : ∀ φ : ↥(Problem.dirichlet.testSubmodule Ω p),
      ℒ φ = ∫ x in (Ω : Set (Fin n → ℝ)),
        dot (Gℒ x) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
    (α : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hα : IsEnergyMeasure Problem.dirichlet Ω hΩb p α)
    (U : SobolevSpace Ω p) (hU : SatisfiesEnergyEquation Problem.dirichlet Ω hΩb hΩL p a α ℒ U) :
    -- (bd1) `D_U(φ) = 0` on `W^{1,p}_0(Ω) ∩ L^∞(Ω)`
    (∀ (φ : SobolevSpace Ω p) (hφ : MemLp φ.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))),
      φ ∈ zeroTraceSubspace Ω p → ∀ d : ℝ,
        IsBoundaryAction Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ℒ Gℒ hGℒ hGℒeq α hα U hU
          φ hφ d → d = 0) ∧
    -- (bd1) therefore `D_U(φ₁) = D_U(φ₂)` when `Tr φ₁ = Tr φ₂`
    (∀ (φ₁ : SobolevSpace Ω p) (hφ₁ : MemLp φ₁.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
      (φ₂ : SobolevSpace Ω p) (hφ₂ : MemLp φ₂.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))),
      (Submodule.Quotient.mk φ₁ : TraceSpace Ω hΩb hΩL p) = Submodule.Quotient.mk φ₂ →
      ∀ d₁ d₂ : ℝ,
        IsBoundaryAction Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ℒ Gℒ hGℒ hGℒeq α hα U hU
          φ₁ hφ₁ d₁ →
        IsBoundaryAction Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ℒ Gℒ hGℒ hGℒeq α hα U hU
          φ₂ hφ₂ d₂ → d₁ = d₂) ∧
    -- (bd2) comparison with an energy solution with the same trace
    (∀ (β : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
      (hβ : IsEnergyMeasure Problem.dirichlet Ω hΩb p β)
      (W : SobolevSpace Ω p) (hW : SatisfiesEnergyEquation Problem.dirichlet Ω hΩb hΩL p a β ℒ W),
      (Submodule.Quotient.mk W : TraceSpace Ω hΩb hΩL p) = Submodule.Quotient.mk U →
      ∀ (φ : SobolevSpace Ω p) (hφ : MemLp φ.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
        (d₁ d₂ : ℝ),
        IsBoundaryAction Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ℒ Gℒ hGℒ hGℒeq α hα U hU
          φ hφ d₁ →
        IsBoundaryAction Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ℒ Gℒ hGℒ hGℒeq β hβ W hW
          φ hφ d₂ →
        |d₁ - d₂| ≤ (eLpNorm φ.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal *
          (SignedMeasure.totalVariation (α - β) Set.univ).toReal) := by
  have htrace := lem_bdry.trace Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth
    ℒ Gℒ hGℒ hGℒeq α hα U hU
  refine ⟨htrace.1, htrace.2, ?_⟩
  intro β hβ W hW htr φ hφ d₁ d₂ hd₁ hd₂
  exact lem_bdry.comparison Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth
    ℒ Gℒ hGℒ hGℒeq α hα U hU β hβ W hW htr φ hφ d₁ d₂ hd₁ hd₂

end PLaplace.Paper

end
