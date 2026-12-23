/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsStrictEnergyApproximationDirichlet
public import LeanPool.SolaUnique.Frozen.Solution.IsStrictEnergyApproximationNeumann
public import LeanPool.SolaUnique.Paper.Intro.Datasol.SignedData
public import LeanPool.SolaUnique.Paper.Prelim.Centered
public import LeanPool.SolaUnique.Paper.Pure.EqJh
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

import LeanPool.SolaUnique.Paper.Intro.EnergySol.WellPosedness
import LeanPool.SolaUnique.Paper.Pure.LemJh
import LeanPool.SolaUnique.Library.Common.Sobolev.DualLoads
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-! # Loads: Discrete Exists -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace PLaplace.Paper

private theorem discretized_density_energy {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hfΩ : tsupport f ⊆ (Ω : Set (Fin n → ℝ))) :
    let μ := volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))
    let σ := μ.withDensityᵥ (fun x => f (x : Fin n → ℝ))
    IsEnergyMeasure P Ω hΩb p σ ∧ σ Set.univ = ∫ x in (Ω : Set (Fin n → ℝ)), f x := by
  intro μ σ
  have hC : MeasurableSet (P.carrier Ω) := by
    cases P
    · exact Ω.isOpen.measurableSet
    · exact isClosed_closure.measurableSet
  have hCcl := carrier_subset_closure P Ω
  have hΩC : (Ω : Set (Fin n → ℝ)) ⊆ P.carrier Ω := by
    cases P
    · exact Set.Subset.rfl
    · exact subset_closure
  have hfi : Integrable (fun x : ↥(P.carrier Ω) => f x) μ :=
    (integrableOn_iff_comap_subtypeVal hC).1
      (hf.continuous.integrable_of_hasCompactSupport hfc).integrableOn
  have hzero (x : Fin n → ℝ) (hx : x ∉ (Ω : Set (Fin n → ℝ))) : f x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hfΩ h))
  have hσmass : σ Set.univ = ∫ x in (Ω : Set (Fin n → ℝ)), f x := by
    change μ.withDensityᵥ (fun x => f (x : Fin n → ℝ)) Set.univ = _
    rw [withDensityᵥ_apply hfi MeasurableSet.univ, setIntegral_univ]
    change (∫ x : ↥(P.carrier Ω), f x ∂(volume.comap Subtype.val)) = _
    rw [integral_subtype_comap hC]
    exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hC.nullMeasurableSet hΩC
      (ae_of_all _ fun x hx => hzero x hx.2)
  have hσvar : σ.variation = μ.withDensity (fun x : ↥(P.carrier Ω) => ‖f x‖ₑ) :=
    Measure.variation_withDensityᵥ hfi
  have hfiniteσ : IsFiniteMeasure σ.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have hfiniteΩ : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  obtain ⟨B, hB⟩ := hf.continuous.bounded_above_of_compact_support hfc
  have hB0 : 0 ≤ B := (norm_nonneg (f 0)).trans (hB 0)
  obtain ⟨K, hK0, hK⟩ := exists_integral_abs_le_Lp_norm (Ω := Ω) hΩb.measure_lt_top.ne p
  refine ⟨⟨B * K, fun φ hφ => ?_⟩, hσmass⟩
  have hφs : ContDiff ℝ ∞ φ := by
    cases P
    · exact hφ.1
    · exact hφ
  obtain ⟨M, hM⟩ := hΩb.isCompact_closure.bddAbove_image hφs.continuous.norm.continuousOn
  have hφi : σ.Integrable (fun x : ↥(P.carrier Ω) => φ x) :=
    Integrable.of_bound (hφs.continuous.comp continuous_subtype_val).aestronglyMeasurable M
      (ae_of_all _ fun x => hM (Set.mem_image_of_mem _ (hCcl x.property)))
  have memLp_restrict {E : Type} [NormedAddCommGroup E] {g : (Fin n → ℝ) → E}
      (hg : Continuous g) : MemLp g (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    obtain ⟨D, hD⟩ := hΩb.isCompact_closure.bddAbove_image hg.norm.continuousOn
    exact MemLp.of_bound hg.aestronglyMeasurable D
      ((ae_restrict_iff' Ω.isOpen.measurableSet).2
        (ae_of_all _ fun x hx => hD (Set.mem_image_of_mem _ (subset_closure hx))))
  have hgrad : Continuous (fun x i => fderiv ℝ φ x (Pi.single i 1) : (Fin n → ℝ) → Fin n → ℝ) :=
    continuous_pi fun _ => (hφs.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨w, hw, _⟩ := exists_sobolev_of_memSobolev_fact
    ⟨memLp_restrict hφs.continuous, memLp_restrict hgrad, hasWeakGradient_of_contDiff hφs⟩
  refine ⟨w, hw, hφi, ?_⟩
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hL : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one fun x => ?_
    rw [one_mul]
    exact (L x).opNorm_le_bound (norm_nonneg _) fun y => by
      change ‖y * x‖ ≤ ‖x‖ * ‖y‖
      rw [norm_mul, mul_comm]
  change ‖∫ᵛ x, φ x.val ∂[L; σ]‖ ≤ B * K * ‖w‖
  calc
    _ ≤ ∫ x : ↥(P.carrier Ω), ‖φ x.val‖ ∂σ.variation :=
      by
        refine (VectorMeasure.norm_integral_le_integral_norm (B := L)).trans ?_
        have hI : 0 ≤ ∫ x : ↥(P.carrier Ω), ‖φ x.val‖ ∂σ.variation :=
          integral_nonneg (fun _ => norm_nonneg _)
        simpa only [one_mul] using (mul_le_mul_of_nonneg_right hL hI)
    _ = ∫ x in (Ω : Set (Fin n → ℝ)), ‖f x‖ * ‖φ x‖ := by
      have hfm : Measurable (fun x : ↥(P.carrier Ω) => ‖f x.val‖ₑ) :=
        (hf.continuous.comp continuous_subtype_val).eNorm.measurable
      rw [hσvar, integral_withDensity_eq_integral_toReal_smul hfm
        (ae_of_all _ fun _ => eNorm_lt_top) (fun x => ‖φ x.val‖)]
      simp only [toReal_eNorm, smul_eq_mul]
      change (∫ x : ↥(P.carrier Ω), ‖f x.val‖ * ‖φ x.val‖ ∂(volume.comap Subtype.val)) = _
      rw [integral_subtype_comap hC (fun x => ‖f x‖ * ‖φ x‖)]
      exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hC.nullMeasurableSet hΩC
        (ae_of_all _ fun x hx => by rw [hzero x hx.2, norm_zero, zero_mul])
    _ ≤ ∫ x in (Ω : Set (Fin n → ℝ)), B * ‖w.value x‖ := by
      have hφΩ : Integrable φ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
        ((Lp.memLp w.value).integrable (ENNReal.one_le_ofReal.2 Fact.out)).congr hw
      apply integral_mono_ae
      · exact hφΩ.norm.bdd_mul hf.continuous.norm.aestronglyMeasurable
          (ae_of_all _ fun x => by simpa only [norm_norm] using hB x)
      · exact ((Lp.memLp w.value).integrable (ENNReal.one_le_ofReal.2 Fact.out)).norm.const_mul B
      · filter_upwards [hw] with x hx
        rw [← hx]
        exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
    _ = B * ∫ x in (Ω : Set (Fin n → ℝ)), |w.value x| := by
      simp only [Real.norm_eq_abs, integral_const_mul]
    _ ≤ B * (K * ‖w.value‖) := mul_le_mul_of_nonneg_left (hK _) hB0
    _ ≤ B * K * ‖w‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sobolev_norm_value_le _) hK0) hB0

/-- `prop:loads#discrete-exists`. The smoothed datum with the fixed
load has an energy solution at every positive scale. Along every sequence of positive scales
tending to zero these solutions form a strict energy approximation. -/
theorem prop_loads.discrete_exists {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (P : Problem)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (lam : SignedMeasure ↥(P.carrier Ω)) (g : PrescribedTrace P Ω hΩb hΩL p)
    (ℒ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) :
    let Balanced : Prop := match P, lam, ℒ with
      | .dirichlet, _, _ => True
      | .neumann, lam, ℒ => IsNeumannBalanced Ω hΩb p lam ℒ
    let datum (h : ℝ) (hh : 0 < h) :=
      (volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
        (fun x => (smoothMeasureDiscretization Ω hΩb h hh).1 P lam (x : Fin n → ℝ))
    let Prescribed : SobolevSpace Ω p → Prop := match P, g with
      | .dirichlet, g => fun U => Submodule.Quotient.mk U = g
      | .neumann, _ => fun U => ∫ x in (Ω : Set (Fin n → ℝ)), U.value x = 0
    Balanced →
    (∀ (h : ℝ) (hh : 0 < h), ∃ U : SobolevSpace Ω p,
      SatisfiesEnergyEquation P Ω hΩb hΩL p b (datum h hh) ℒ U ∧ Prescribed U) ∧
    ∀ (h : ℕ → ℝ) (hh : ∀ i, 0 < h i), Tendsto h atTop (𝓝 0) →
      ∀ U : ℕ → SobolevSpace Ω p,
        (∀ i, SatisfiesEnergyEquation P Ω hΩb hΩL p b (datum (h i) (hh i)) ℒ (U i) ∧
          Prescribed (U i)) →
        match P, lam, g, ℒ, (fun i => datum (h i) (hh i)) with
        | .dirichlet, lam, g, ℒ, μs =>
          IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p b lam ℒ g μs (fun _ => ℒ) (fun _ => g) U
        | .neumann, lam, _, ℒ, μs =>
          IsStrictEnergyApproximationNeumann Ω hΩb hΩL p b lam ℒ μs (fun _ => ℒ) U := by
  intro Balanced datum Prescribed hbal
  have hJh := lem_Jh Ω hΩb hΩc hΩL P lam
  have hd (h : ℝ) (hh : 0 < h) :
      IsEnergyMeasure P Ω hΩb p (datum h hh) ∧ (datum h hh) Set.univ = lam Set.univ := by
    obtain ⟨hs, _, hm, _⟩ := hJh.1 h hh
    obtain ⟨he, hmass⟩ := discretized_density_energy P Ω hΩb p hs.1 hs.2.1 hs.2.2
    exact ⟨he, hmass.trans hm⟩
  have hstrict (h : ℕ → ℝ) (hh : ∀ i, 0 < h i) (ht : Tendsto h atTop (𝓝 0)) :
      IsStrictlyConvergent P Ω hΩb (fun i => datum (h i) (hh i)) lam :=
    (hJh.2 h hh ht).2.2
  obtain ⟨ν, Λ, hν, hνΛ, hbstruct, _⟩ := hb
  have hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ b := by
    filter_upwards [hbstruct.2.2.2.2] with x hx z z₁ z₂
    exact ⟨(hx z z₁ z₂).1.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) (zero_le_one.trans hbstruct.2.2.2.1)), (hx z z₁ z₂).2⟩
  obtain ⟨hDir, hNeu⟩ := energy_sol.well_posedness Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ b
    hbstruct.1 hgrowth
  cases P with
  | dirichlet =>
    refine ⟨fun h hh => (hDir _ (hd h hh).1 ℒ g).exists, ?_⟩
    intro h hh ht U hU
    exact ⟨fun i => (hd (h i) (hh i)).1, hU, hstrict h hh ht, tendsto_const_nhds,
      tendsto_const_nhds⟩
  | neumann =>
    have hb' (h : ℝ) (hh : 0 < h) : IsNeumannBalanced Ω hΩb p (datum h hh) ℒ := by
      change IsNeumannBalanced Ω hΩb p lam ℒ at hbal
      unfold IsNeumannBalanced at *
      rw [(hd h hh).2]
      exact hbal
    refine ⟨?_, ?_⟩
    · intro h hh
      obtain ⟨U, hU, _⟩ := ((hNeu _ (hd h hh).1 ℒ).2 (hb' h hh)).1
      exact ⟨U, hU.2, hU.1⟩
    · intro h hh ht U hU
      exact ⟨fun i => (hd (h i) (hh i)).1, fun i => (hU i).1, hstrict h hh ht,
        tendsto_const_nhds, fun i => hb' (h i) (hh i), fun i => (hU i).2⟩

end PLaplace.Paper

end
