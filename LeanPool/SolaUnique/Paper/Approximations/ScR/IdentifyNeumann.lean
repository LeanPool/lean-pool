/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Theorem.AbsoluteRenormalizedNeumannWellPosed
public import LeanPool.SolaUnique.Paper.Intro.Thm3N.Balance
public import LeanPool.SolaUnique.Paper.Approximations.ScR.DiagonalValues
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # Sc R: Identify Neumann -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PLaplace.Paper

/-- `eq:sc-R#identify-neumann`. Subtracting the means from the diagonal
truncations preserves their `L¹` limit because the cluster point already has zero mean.
The strict Neumann selection theorem identifies that limit with the normalized solution. -/
theorem eq_sc_R.identify_neumann {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (hA : IsCaratheodory Ω A) (hhom : SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A)
    (hrate : SatisfiesRate Ω p hp hpn ν Λ hν hνΛ a A)
    (lam : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (lams : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
    (ℒs : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (hweak : ∀ φ : C(↥(Problem.neumann.carrier Ω), ℝ),
      Tendsto (fun j => ∫ᵛ x, φ x ∂<•(lams j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•lam)))
    (hℒ : Tendsto ℒs atTop (𝓝 ℒ))
    (hbal : ∀ j, IsNeumannBalanced Ω hΩb p (lams j) (ℒs j))
    (u u₀ : (Fin n → ℝ) → ℝ)
    (hu : IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a lam ℒ u)
    (huMean : ∫ x in (Ω : Set (Fin n → ℝ)), u x = 0)
    (lamsDiag : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
    (ℒsDiag : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (T Z : ℕ → SobolevSpace Ω p)
    (hstrict : IsStrictEnergyApproximationNeumann Ω hΩb hΩL p a lam ℒ lamsDiag ℒsDiag Z) :
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    let mean (f : (Fin n → ℝ) → ℝ) := (volume.real (Ω : Set (Fin n → ℝ)))⁻¹ * ∫ x, f x ∂μ
    (∀ l, Z l = T l - mean (T l).value • oneSobolev Ω hΩb p) →
    Integrable u₀ μ → (∫ x, u₀ x ∂μ = 0) →
    Tendsto (fun l => eLpNorm (fun x => (T l).value x - u₀ x) 1 μ) atTop (𝓝 0) →
    Tendsto (fun l => eLpNorm (fun x => (Z l).value x - u x) 1 μ) atTop (𝓝 0) ∧
    Tendsto (fun l => eLpNorm (fun x => (Z l).value x - (u₀ x - mean u₀)) 1 μ) atTop (𝓝 0) ∧
    u₀ =ᵐ[μ] u := by
  dsimp only
  intro hZ hu₀ hu₀mean hT
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  let mean (f : (Fin n → ℝ) → ℝ) := (volume.real (Ω : Set (Fin n → ℝ)))⁻¹ * ∫ x, f x ∂μ
  have hb := thm3_n.balance Ω hΩb hΩc hΩL p hp hpn lam ℒ lams ℒs hweak hℒ hbal
  obtain ⟨u', _, hunique, _, hselect, _⟩ :=
    (absoluteRenormalized_neumann_wellPosed Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A
      ha hgrowth hA hhom hrate lam ℒ).2 hb
  have heq := hunique u ⟨hu, huMean⟩
  obtain ⟨D, hconv, _⟩ := hselect lamsDiag ℒsDiag Z hstrict
  have h₁ : 1 < sStar n p hp hpn := (by linarith : 1 < p - 1).trans (sStar_spec n p hp hpn).1
  obtain ⟨hu', hZu', _⟩ := hconv 1 le_rfl h₁
  have hZu : Tendsto (fun l => eLpNorm (fun x => (Z l).value x - u x) 1 μ) atTop (𝓝 0) := by
    refine (show Tendsto (fun l => eLpNorm (fun x => (Z l).value x - u' x) 1 μ) atTop (𝓝 0)
      by simpa only [ENNReal.ofReal_one] using hZu').congr fun l => ?_
    apply eLpNorm_congr_ae
    filter_upwards [heq] with x hx
    rw [hx]
  have hi := tendsto_integral_of_L1' (F := fun l x => (T l).value x) u₀
    (Eventually.of_forall fun l => (Lp.memLp (T l).value).integrable
      (ENNReal.one_le_ofReal.mpr (Fact.out : 1 ≤ p)))
    (hT.congr fun l => congrArg (fun f => eLpNorm f 1 μ) (funext fun x => (Pi.sub_apply _ _
        x).symm))
  have hm : Tendsto (fun l => mean (T l).value) atTop (𝓝 0) := by
    simpa only [mean, hu₀mean, mul_zero] using hi.const_mul (volume.real (Ω : Set (Fin n → ℝ)))⁻¹
  have hm₀ : mean u₀ = 0 := by
    change (volume.real (Ω : Set (Fin n → ℝ)))⁻¹ * (∫ x in (Ω : Set (Fin n → ℝ)), u₀ x) = 0
    rw [hu₀mean, mul_zero]
  have hone : ⇑(oneSobolev Ω hΩb p).value =ᵐ[μ] fun _ => (1 : ℝ) :=
    (memLp_const (1 : ℝ)).coeFn_toLp
  have hZm (l : ℕ) : (Z l).value =ᵐ[μ] fun x => (T l).value x - mean (T l).value := by
    rw [hZ]
    change ⇑((T l).value - mean (T l).value • (oneSobolev Ω hΩb p).value) =ᵐ[μ] _
    filter_upwards [Lp.coeFn_sub (T l).value (mean (T l).value • (oneSobolev Ω hΩb p).value),
      Lp.coeFn_smul (mean (T l).value) (oneSobolev Ω hΩb p).value, hone] with x hx hs h1
    rw [hx, Pi.sub_apply, hs, Pi.smul_apply, h1, smul_eq_mul, mul_one]
  have hmk : Tendsto (fun l => eLpNorm (fun _ : Fin n → ℝ => -(mean (T l).value)) 1 μ)
      atTop (𝓝 0) := by
    have hlim := ENNReal.Tendsto.mul_const
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hm.neg.norm)
      (b := μ Set.univ) (Or.inr (measure_ne_top μ _))
    have ht : Tendsto (fun l => ENNReal.ofReal ‖-(mean (T l).value)‖ * μ Set.univ) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, neg_zero, norm_zero, ENNReal.ofReal_zero, zero_mul] using
          hlim
    refine ht.congr fun l => ?_
    symm
    rw [eLpNorm_const' _ one_ne_zero ENNReal.one_ne_top, ENNReal.toReal_one, div_one,
        ENNReal.rpow_one,
      ← ofReal_norm]
  have hZu₀ : Tendsto (fun l => eLpNorm (fun x => (Z l).value x - u₀ x) 1 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hT.add hmk) (fun _ => zero_le) fun l => ?_
    rw [eLpNorm_congr_ae (show (fun x => (Z l).value x - u₀ x) =ᵐ[μ]
        (fun x => (T l).value x - u₀ x) + (fun _ => -(mean (T l).value)) by
      filter_upwards [hZm l] with x hx
      rw [hx, Pi.add_apply]
      ring)]
    exact eLpNorm_add_le le_rfl
  refine ⟨hZu, ?_, ?_⟩
  · change Tendsto (fun l => eLpNorm (fun x => (Z l).value x - (u₀ x - mean u₀)) 1 μ) atTop (𝓝 0)
    rw [hm₀]
    simpa only [sub_zero] using hZu₀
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
