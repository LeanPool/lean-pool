/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Existence.DU
public import LeanPool.SolaUnique.Frozen.Sobolev.TraceSpace

import LeanPool.SolaUnique.Paper.Prelim.EnergylemMeasure
import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability
import LeanPool.SolaUnique.Library.DMOP.ReverseLevels.Tail

/-! # Bdry: Trace -/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `lem:bdry#trace`: the boundary action vanishes on
bounded zero-trace tests and agrees on bounded tests of the same trace. -/
theorem lem_bdry.trace {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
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
    (∀ (φ : SobolevSpace Ω p) (hφ : MemLp φ.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))),
      φ ∈ zeroTraceSubspace Ω p → ∀ d : ℝ,
        IsBoundaryAction Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ℒ Gℒ hGℒ hGℒeq α hα U hU
          φ hφ d → d = 0) ∧
    (∀ (φ₁ : SobolevSpace Ω p) (hφ₁ : MemLp φ₁.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
      (φ₂ : SobolevSpace Ω p) (hφ₂ : MemLp φ₂.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))),
      (Submodule.Quotient.mk φ₁ : TraceSpace Ω hΩb hΩL p) = Submodule.Quotient.mk φ₂ →
      ∀ d₁ d₂ : ℝ,
        IsBoundaryAction Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ℒ Gℒ hGℒ hGℒeq α hα U hU
          φ₁ hφ₁ d₁ →
        IsBoundaryAction Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ℒ Gℒ hGℒ hGℒeq α hα U hU
          φ₂ hφ₂ d₂ → d₁ = d₂) := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have hp₁ : 1 < p := one_lt_two.trans hp
  let q := ENNReal.ofReal (conjExponent n p hp hpn)
  let : q.HolderConjugate (ENNReal.ofReal p) :=
    (Real.HolderConjugate.conjExponent hp₁).symm.ennrealOfReal
  let g : (Fin n → ℝ) → (Fin n → ℝ) := fun x => a x (WithLp.ofLp (U.grad x)) - Gℒ x
  have hpair := (energylem_measure Ω hΩb hΩc hΩL p hp hpn).1 Problem.dirichlet α hα
  have hzero (φ : SobolevSpace Ω p) (hφ : MemLp φ.value ⊤ μ)
      (hz : φ ∈ zeroTraceSubspace Ω p) (d : ℝ)
      (hd : IsBoundaryAction Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ℒ Gℒ hGℒ hGℒeq α hα U hU
        φ hφ d) : d = 0 := by
    let ψ : Problem.dirichlet.testSubmodule Ω p := ⟨φ, hz⟩
    obtain ⟨L, hL, hE⟩ := hU
    obtain ⟨f, hf⟩ := hd.2.1
    have hGdot : Integrable (fun x => dot (Gℒ x) (WithLp.ofLp (φ.grad x))) μ :=
      integrable_dot hGℒ (memLp_gradField φ)
    rw [(hd.2.2 f hf).2]
    simp only [dot_sub_left]
    rw [integral_sub (hE ψ).1 hGdot, (hE ψ).2, ← hGℒeq ψ, add_sub_cancel_right,
      (hpair.2.2 L hL ψ hφ f hf).2, sub_self]
  refine ⟨hzero, ?_⟩
  intro φ₁ hb₁ φ₂ hb₂ htr d₁ d₂ hd₁ hd₂
  let φ := φ₁ - φ₂
  have hval : ⇑φ.value =ᵐ[μ] fun x => φ₁.value x - φ₂.value x := Lp.coeFn_sub _ _
  have hgrad : (fun x => WithLp.ofLp (φ.grad x)) =ᵐ[μ]
      fun x => WithLp.ofLp (φ₁.grad x) - WithLp.ofLp (φ₂.grad x) := by
    filter_upwards [Lp.coeFn_sub φ₁.grad φ₂.grad] with x hx
    exact congrArg WithLp.ofLp hx
  have hb : MemLp φ.value ⊤ μ := (memLp_congr_ae hval).2 (hb₁.sub hb₂)
  have hz : φ ∈ zeroTraceSubspace Ω p := (Submodule.Quotient.eq _).mp htr
  obtain ⟨f₁, hf₁⟩ := hd₁.2.1
  obtain ⟨f₂, hf₂⟩ := hd₂.2.1
  let f : (Fin n → ℝ) → ℝ := fun x => f₁ x - f₂ x
  have hf : IsQuasiRepOn p Problem.dirichlet Ω hΩb hΩL φ f := by
    have hfq : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) f :=
      DMOP.DR1_qc_comp₂ hp₁ (by fun_prop : Continuous (Function.uncurry (· - · : ℝ → ℝ → ℝ)))
        hf₁.1 hf₂.1
    have hfa : f =ᵐ[μ] φ.value := by
      filter_upwards [hf₁.2.1, hf₂.2.1, hval] with x h₁ h₂ hφ
      simp only [f, h₁, h₂, hφ]
    refine ⟨hfq, hfa, ?_⟩
    intro w F hw hF
    exact Capacity.qe_eq_of_ae_eq hp₁ Ω hfq
      (DMOP.DR1_qc_mono hF.1 (Set.subset_univ _))
      (hfa.trans (hw.symm.trans (Filter.EventuallyEq.symm (ae_restrict_of_ae hF.2))))
  obtain ⟨d, hd⟩ := eq_DU.exists_value Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth
    ℒ Gℒ hGℒ hGℒeq α hα U hU φ hb
  have hgradIntegral :
      (∫ x, dot (g x) (WithLp.ofLp (φ.grad x)) ∂μ) =
        (∫ x, dot (g x) (WithLp.ofLp (φ₁.grad x)) ∂μ) -
          ∫ x, dot (g x) (WithLp.ofLp (φ₂.grad x)) ∂μ := by
    rw [← integral_sub hd₁.1 hd₂.1]
    apply integral_congr_ae
    filter_upwards [hgrad] with x hx
    rw [hx, dot_sub_right]
  obtain ⟨hi₁, he₁⟩ := hd₁.2.2 f₁ hf₁
  obtain ⟨hi₂, he₂⟩ := hd₂.2.2 f₂ hf₂
  have hmeasureIntegral :
      (∫ᵛ x, f (x : Fin n → ℝ) ∂<•α) =
        (∫ᵛ x, f₁ (x : Fin n → ℝ) ∂<•α) - ∫ᵛ x, f₂ (x : Fin n → ℝ) ∂<•α :=
    VectorMeasure.integral_sub hi₁ hi₂
  have he := (hd.2.2 f hf).2
  change d = (∫ x, dot (g x) (WithLp.ofLp (φ.grad x)) ∂μ) -
      ∫ᵛ x, f (x : Fin n → ℝ) ∂<•α at he
  rw [hgradIntegral, hmeasureIntegral, hzero φ hb hz d hd] at he
  linarith

end PLaplace.Paper

end
