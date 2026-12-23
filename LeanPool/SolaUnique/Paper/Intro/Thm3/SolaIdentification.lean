/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Approximations.Lsa.Sola
public import LeanPool.SolaUnique.Paper.Intro.Thm3.DensityReduction
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # Thm3: Sola Identification -/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

private theorem l1_limit_ae_eq_of_selects {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (U : ℕ → SobolevSpace Ω p) {u v : (Fin n → ℝ) → ℝ}
    (hselect : Selects Ω hΩb p hp hpn a U v)
    (hu : MemLp u 1 (volume.restrict (Ω : Set (Fin n → ℝ))))
    (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
    (hlim : Tendsto (fun k => eLpNorm (fun x => (U (ψ k)).value x - u x) 1
      (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0)) :
    u =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v := by
  have hn : (2 : ℝ) < n := hp.trans hpn
  have hs : (1 : ℝ) < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) := by
    rw [lt_div_iff₀ (by linarith : 0 < (n : ℝ) - 1), one_mul]
    nlinarith [mul_pos (show (0 : ℝ) < n by linarith) (show 0 < p - 2 by linarith)]
  obtain ⟨G, hSob, _⟩ := hselect
  obtain ⟨hvSob, hvlim, _⟩ := hSob 1 le_rfl hs
  have hv : MemLp v 1 (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    simpa only [ENNReal.ofReal_one] using hvSob.1
  have hvlim' : Tendsto (fun k => eLpNorm (fun x => (U (ψ k)).value x - v x) 1
      (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_one, Function.comp_def] using hvlim.comp hψ.tendsto_atTop
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hp₁ : (1 : ENNReal) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  have hU₁ (k : ℕ) : MemLp (fun x => (U (ψ k)).value x) 1
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (Lp.memLp (U (ψ k)).value).mono_exponent hp₁
  have hto_u := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun k x => (U (ψ k)).value x) hU₁ u hu).mpr hlim
  have hto_v := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun k x => (U (ψ k)).value x) hU₁ v hv).mpr hvlim'
  exact (MemLp.toLp_eq_toLp_iff hu hv).mp (tendsto_nhds_unique hto_u hto_v)

/-- `thm3#sola-identification`. Every SOLA for
the homogeneous Dirichlet problem agrees a.e. with its absolute renormalized solution `uμ`,
which is also the DMOP solution. -/
theorem thm3.sola_identification {n : ℕ}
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
    (ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0)
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) (uμ : (Fin n → ℝ) → ℝ)
    (huμ : IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ 0 0 uμ) :
    IsDMOPRenormalizedSolution Ω hΩb hΩL p hp hpn a μ uμ ∧
      ∀ u : (Fin n → ℝ) → ℝ, IsSola Ω hΩb hΩL p hp hpn ν Λ hν hνΛ
        a A ha hgrowth hA hhom hrate ha0 μ u →
        u =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] uμ := by
  have hdmop := (thm1.homogeneous_dmop Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ
    a A ha hgrowth hA hhom hrate ha0).2 μ
  refine ⟨(hdmop.2.1 uμ).mp huμ, fun u hu => ?_⟩
  obtain ⟨hu₁, f, hf, U, hU, ψ, hψ, hlim⟩ := hu
  obtain ⟨v, _, huniq, hselect, _⟩ := thm3.density_reduction Ω hΩb hΩc hΩL p hp hpn
    ν Λ hν hνΛ a A ha hgrowth hA hhom hrate μ f hf U hU
  exact (l1_limit_ae_eq_of_selects Ω hΩb p hp hpn a U hselect hu₁ ψ hψ hlim).trans
    (huniq uμ huμ).symm

end PLaplace.Paper

end
