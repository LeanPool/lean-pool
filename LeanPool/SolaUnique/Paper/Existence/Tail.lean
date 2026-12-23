/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsAbsoluteRenormalizedDirichletSolution
public import LeanPool.SolaUnique.Frozen.Solution.IsAbsoluteRenormalizedNeumannSolution
public import LeanPool.SolaUnique.Frozen.Solution.IsNeumannBalanced
public import LeanPool.SolaUnique.Frozen.Measure.ProblemIsSmoothTest
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth
public import LeanPool.SolaUnique.Paper.Prelim.Ramps
import LeanPool.SolaUnique.Paper.Existence.Tail.Translation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Tail tests and Neumann translations (`lem:tail`)

The field `B` is Carathéodory and satisfies (growth),
and `u` is an absolute renormalized solution for `(B, λ, ℒ)` (Definition
`defsol`), in the Dirichlet problem with some trace `g`, in the Neumann problem without one. The
problem `P` is an argument, and the hypothesis on `u` is the solution notion of `P`.

The objects of Definition `defsol` that the clauses read — `Du`, `ũ` of (R2) and the capacitary
decomposition `λ = λ_d + λ_c⁺ − λ_c⁻` — are quantified over: every weak gradient `G` of `u`
(`u ∈ W^{1,1}(Ω)` by (R1)), every function `ũ` with the property of (R2), and the decomposition.
`e = B(x, Du) · Du`.

* (i) One `C_u` for all `N ≥ 1` and `t > 0`:
  `∫_{N<|u|<2N} |Du|^p ≤ C_u N`, `∫_{|u|<t} |Du|^p ≤ C_u (1 + t)`; and
  `N⁻¹ ∫_{N<|u|<2N} e₋ ≤ C₀ |Ω| / N`, where `C₀` is the constant of (eq:coercive)
  (`lem_coercive`); the bound is stated for every `C₀` for which (eq:coercive) holds with
  `c₀ = ν/2`, in particular for that one. The integrals of the nonnegative `|Du|^p` and `e₋` are
  lower Lebesgue integrals, so no integrability is presupposed.
* (ii) Tests `φ ∈ C_c^∞(Ω)` (Dirichlet) or `φ ∈ C¹(closure Ω)` (Neumann; Section 1.3: restrictions
  of `C¹` functions defined in a neighborhood of `closure Ω`, `IsC1OnClosure`). For every bounded
  Lipschitz `h` with compactly supported derivative and limits `h(±∞)`: (eq:tail-id), for every
  element of `V` with value `h(u) φ` (and one exists); (distr) for `B`; and (eq:strip-id) for
  `κ ≥ 0`, `ℓ > 0`, `σ ∈ {−1, 1}` with `𝓑 = B_{κ,ℓ}(σu)` (`ramp`), `λ_c^1 = λ_c⁺`,
  `λ_c^{-1} = λ_c⁻`. Each identity states the integrability of its Lebesgue integrands and the
  `λ_d`-integrability of its diffuse integrand. `Dφ` is the classical gradient; `D[h(u)φ]` the
  gradient of the Sobolev class.
* (iii) In the Neumann problem: `λ(closure Ω) + ℒ(1) = 0`, and `u + c̃` is an absolute
  renormalized solution for `(B, λ, ℒ)` for every `c̃ ∈ ℝ`.
-/

@[expose] public section

namespace PLaplace.Paper

/-- The class `C¹(closure Ω)` of Section 1.3: restrictions to `closure Ω` of `C¹` functions
defined in a neighborhood of `closure Ω`. -/
def IsC1OnClosure {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (φ : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ O : Set (Fin n → ℝ), IsOpen O ∧ closure (Ω : Set (Fin n → ℝ)) ⊆ O ∧ ContDiffOn ℝ 1 φ O

end PLaplace.Paper

end

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

/-- `lem:tail`: (i) the tail energy bounds, (ii) the tail identity, the
distributional equation and the strip identity, (iii) the Neumann balance and translations. -/
theorem lem_tail {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (_hB : IsCaratheodory Ω B)
    (_hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    (μ : SignedMeasure ↥(P.carrier Ω)) (ℒ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (u : (Fin n → ℝ) → ℝ)
    (_hu : match P, μ, ℒ with
      | .dirichlet, μ, ℒ => ∃ g : TraceSpace Ω hΩb hΩL p,
          IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn B μ ℒ g u
      | .neumann, μ, ℒ => IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn B μ ℒ u) :
    -- (i) (eq:tail-energy), with one constant `C_u`
    (∃ Cu : ℝ, ∀ G : (Fin n → ℝ) → (Fin n → ℝ), MemSobolev Ω 1 le_rfl u G →
      (∀ N : ℝ, 1 ≤ N →
        ∫⁻ x in {x | N < |u x| ∧ |u x| < 2 * N}, ENNReal.ofReal (len (G x) ^ p)
          ∂(volume.restrict (Ω : Set (Fin n → ℝ))) ≤ ENNReal.ofReal (Cu * N)) ∧
      ∀ t : ℝ, 0 < t →
        ∫⁻ x in {x | |u x| < t}, ENNReal.ofReal (len (G x) ^ p)
          ∂(volume.restrict (Ω : Set (Fin n → ℝ))) ≤ ENNReal.ofReal (Cu * (1 + t))) ∧
    -- (i) the negative parts of the band energies
    (∀ G : (Fin n → ℝ) → (Fin n → ℝ), MemSobolev Ω 1 le_rfl u G →
      ∀ C₀ : ℝ, (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ z : Fin n → ℝ,
          ν / 2 * len z ^ p - C₀ ≤ dot (B x z) z) →
      ∀ N : ℝ, 0 < N →
        ENNReal.ofReal N⁻¹ *
            ∫⁻ x in {x | N < |u x| ∧ |u x| < 2 * N}, ENNReal.ofReal (-dot (B x (G x)) (G x))
              ∂(volume.restrict (Ω : Set (Fin n → ℝ))) ≤
          ENNReal.ofReal (C₀ * (volume (Ω : Set (Fin n → ℝ))).toReal / N)) ∧
    -- (ii)
    (∀ G : (Fin n → ℝ) → (Fin n → ℝ), MemSobolev Ω 1 le_rfl u G →
     ∀ ut : (Fin n → ℝ) → ℝ,
      (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
        IsQuasiRepOn p P Ω hΩb hΩL w (fun x => trunc k hk (ut x))) →
     ∀ (μd : SignedMeasure ↥(P.carrier Ω)) (μp μm : FiniteMeasure ↥(P.carrier Ω)),
      IsCapacitaryDecomposition p P Ω hΩb μ μd μp μm →
     ∀ φ : (Fin n → ℝ) → ℝ,
      (match P with
        | .dirichlet => Problem.dirichlet.IsSmoothTest Ω φ
        | .neumann => IsC1OnClosure Ω φ) →
      -- (eq:tail-id)
      (∀ h : ℝ → ℝ, (∃ K, LipschitzWith K h) → (∃ M : ℝ, ∀ s, |h s| ≤ M) →
        HasCompactSupport (deriv h) →
        ∀ hplus hminus : ℝ, Tendsto h atTop (𝓝 hplus) → Tendsto h atBot (𝓝 hminus) →
        (∃ w : ↥(P.testSubmodule Ω p),
          (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
            (fun x => h (u x) * φ x)) ∧
        ∀ w : ↥(P.testSubmodule Ω p),
          (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
            (fun x => h (u x) * φ x) →
          Integrable (fun x => dot (B x (G x)) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
            (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
          μd.Integrable (fun x => h (ut (x : Fin n → ℝ)) * φ (x : Fin n → ℝ)) ∧
          ∫ x in (Ω : Set (Fin n → ℝ)),
              dot (B x (G x)) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)) =
            (∫ᵛ x, h (ut (x : Fin n → ℝ)) * φ (x : Fin n → ℝ) ∂<•μd) + ℒ w +
              hplus * (∫ x, φ (x : Fin n → ℝ) ∂(μp : Measure ↥(P.carrier Ω))) -
              hminus * ∫ x, φ (x : Fin n → ℝ) ∂(μm : Measure ↥(P.carrier Ω))) ∧
      -- (distr) for `B`
      (Integrable (fun x => dot (B x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        (∃ w : ↥(P.testSubmodule Ω p),
          (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ) ∧
        ∀ w : ↥(P.testSubmodule Ω p),
          (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ →
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (B x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
            (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μ) + ℒ w) ∧
      -- (eq:strip-id)
      (∀ (κ ℓ : ℝ) (hℓ : 0 < ℓ), 0 ≤ κ → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        Integrable (fun x => {y | κ < σ * u y ∧ σ * u y < κ + ℓ}.indicator
            (fun y => φ y * dot (B y (G y)) (G y)) x)
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        Integrable (fun x => ramp κ ℓ hℓ (σ * u x) *
            dot (B x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        μd.Integrable (fun x => ramp κ ℓ hℓ (σ * ut (x : Fin n → ℝ)) * φ (x : Fin n → ℝ)) ∧
        (∃ w : ↥(P.testSubmodule Ω p),
          (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
            (fun x => ramp κ ℓ hℓ (σ * u x) * φ x)) ∧
        ∀ w : ↥(P.testSubmodule Ω p),
          (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
            (fun x => ramp κ ℓ hℓ (σ * u x) * φ x) →
          ℓ⁻¹ * ∫ x in (Ω : Set (Fin n → ℝ)), {y | κ < σ * u y ∧ σ * u y < κ + ℓ}.indicator
              (fun y => φ y * dot (B y (G y)) (G y)) x =
            (∫ x, φ (x : Fin n → ℝ)
              ∂(if σ = 1 then (μp : Measure ↥(P.carrier Ω)) else (μm : Measure ↥(P.carrier Ω)))) +
            σ * (∫ᵛ x, ramp κ ℓ hℓ (σ * ut (x : Fin n → ℝ)) * φ (x : Fin n → ℝ) ∂<•μd) +
            σ * ℒ w -
            σ * ∫ x in (Ω : Set (Fin n → ℝ)), ramp κ ℓ hℓ (σ * u x) *
              dot (B x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))) ∧
    -- (iii) the Neumann problem
    (match P, μ, ℒ with
      | .dirichlet, _, _ => True
      | .neumann, μ, ℒ => IsNeumannBalanced Ω hΩb p μ ℒ ∧
          ∀ c : ℝ, IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn B μ ℒ
            (fun x => u x + c)) := by
  obtain ⟨henergy, hneg⟩ := lem_tail.energy P Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ
    B _hB _hgrowth μ ℒ u _hu
  refine ⟨henergy, hneg, ?_, ?_⟩
  · exact lem_tail.test_identity P Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ
      B _hB _hgrowth μ ℒ u _hu henergy
  · cases P
    · trivial
    · exact lem_tail.translation Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ
        B _hB _hgrowth μ ℒ u _hu

end PLaplace.Paper

end
