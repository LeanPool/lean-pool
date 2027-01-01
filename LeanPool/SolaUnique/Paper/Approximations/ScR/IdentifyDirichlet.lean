/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Theorem.AbsoluteRenormalizedDirichletWellPosed
public import LeanPool.SolaUnique.Paper.Approximations.ScR.DiagonalValues
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # Sc R: Identify Dirichlet -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PLaplace.Paper

/-- `eq:sc-R#identify-dirichlet`. Adding the fixed lift to the truncation
limit gives the cluster point. The strict Dirichlet selection theorem identifies that point
with the absolute renormalized solution. -/
theorem eq_sc_R.identify_dirichlet {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (hA : IsCaratheodory Ω A) (hhom : SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A)
    (hrate : SatisfiesRate Ω p hp hpn ν Λ hν hνΛ a A)
    (lam : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (g : TraceSpace Ω hΩb hΩL p)
    (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
    (u u₀ : (Fin n → ℝ) → ℝ)
    (hu : IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a lam ℒ g u)
    (G : SobolevSpace Ω p) (_hG : Submodule.Quotient.mk G = g)
    (lams : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (ℒs : ℕ → ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
    (T Z : ℕ → SobolevSpace Ω p) (hZ : ∀ l, Z l = G + T l)
    (hstrict : IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p a lam ℒ g
      lams ℒs (fun _ => g) Z) :
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    Integrable u₀ μ →
    Tendsto (fun l => eLpNorm (fun x => (T l).value x - (u₀ x - G.value x)) 1 μ) atTop (𝓝 0) →
    Tendsto (fun l => eLpNorm (fun x => (Z l).value x - u x) 1 μ) atTop (𝓝 0) ∧
    Tendsto (fun l => eLpNorm (fun x => (Z l).value x - u₀ x) 1 μ) atTop (𝓝 0) ∧
    u₀ =ᵐ[μ] u := by
  dsimp only
  intro hu₀ hT
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  obtain ⟨u', _, hunique, _, hselect, _⟩ :=
    absoluteRenormalized_dirichlet_wellPosed Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A
      ha hgrowth hA hhom hrate lam g ℒ
  have heq := hunique u hu
  obtain ⟨D, hconv, _⟩ := hselect lams ℒs (fun _ => g) Z hstrict
  have h₁ : 1 < sStar n p hp hpn := (by linarith : 1 < p - 1).trans (sStar_spec n p hp hpn).1
  obtain ⟨hu', hZu', _⟩ := hconv 1 le_rfl h₁
  have hZu : Tendsto (fun l => eLpNorm (fun x => (Z l).value x - u x) 1 μ) atTop (𝓝 0) := by
    refine (show Tendsto (fun l => eLpNorm (fun x => (Z l).value x - u' x) 1 μ) atTop (𝓝 0)
      by simpa only [ENNReal.ofReal_one] using hZu').congr fun l => ?_
    apply eLpNorm_congr_ae
    filter_upwards [heq] with x hx
    rw [hx]
  have hZu₀ : Tendsto (fun l => eLpNorm (fun x => (Z l).value x - u₀ x) 1 μ) atTop (𝓝 0) := by
    refine hT.congr fun l => ?_
    apply eLpNorm_congr_ae
    have hsum : (Z l).value = G.value + (T l).value := by rw [hZ]; rfl
    filter_upwards [Lp.coeFn_add G.value (T l).value] with x hx
    simp only [hsum, hx, Pi.add_apply]
    ring
  refine ⟨hZu, hZu₀, ?_⟩
  have : Fact (1 ≤ (1 : ENNReal)) := ⟨le_rfl⟩
  have hZLp (l : ℕ) : MemLp (fun x => (Z l).value x) 1 μ :=
    (Lp.memLp (Z l).value).mono_exponent (ENNReal.one_le_ofReal.mpr (Fact.out : 1 ≤ p))
  have huLp : MemLp u 1 μ :=
    MemLp.ae_eq heq.symm (by simpa only [ENNReal.ofReal_one] using hu'.1)
  have h₀Lp : MemLp u₀ 1 μ := memLp_one_iff_integrable.mpr hu₀
  have hlim (z : (Fin n → ℝ) → ℝ) (hz : MemLp z 1 μ)
      (ht : Tendsto (fun l => eLpNorm (fun x => (Z l).value x - z x) 1 μ) atTop (𝓝 0)) :
      Tendsto (fun l => (hZLp l).toLp (fun x => (Z l).value x)) atTop (𝓝 (hz.toLp z)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hZLp _ hz).2
      (ht.congr fun l => congrArg (fun f => eLpNorm f 1 μ) (funext fun x => (Pi.sub_apply _ _
          x).symm))
  have he : h₀Lp.toLp u₀ = huLp.toLp u := tendsto_nhds_unique (hlim u₀ h₀Lp hZu₀) (hlim u huLp hZu)
  exact h₀Lp.coeFn_toLp.symm.trans (he ▸ huLp.coeFn_toLp)

end PLaplace.Paper

end
