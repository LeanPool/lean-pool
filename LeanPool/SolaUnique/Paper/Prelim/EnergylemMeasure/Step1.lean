/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyMeasure
public import LeanPool.SolaUnique.Frozen.Capacity.IsPolar
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

import LeanPool.SolaUnique.Paper.Prelim.CapEquiv.SmallSmoothCutoff
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Sobolev.Trace.Operator
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.Topology.MetricSpace.Polish

/-! # Energylem Measure: Step1 -/

public section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff ENNReal

namespace PLaplace.Paper.energylem_measure

private theorem signedMeasure_compact_polar_eq_zero {n : ℕ} (P : Problem)
    (Ω : Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (μ : SignedMeasure ↥(P.carrier Ω)) (hμ : IsEnergyMeasure P Ω hΩb p μ)
    {K : Set ↥(P.carrier Ω)} (hK : IsCompact K) (hKpol : IsPolar p (Subtype.val '' K)) :
    μ K = 0 := by
  obtain ⟨c, hc⟩ := hμ
  let K' : Set (Fin n → ℝ) := Subtype.val '' K
  have hK' : IsCompact K' := hK.image continuous_subtype_val
  let U : Set (Fin n → ℝ) := match P with
    | .dirichlet => Ω
    | .neumann => univ
  have hU : IsOpen U := by
    cases P
    · exact Ω.isOpen
    · exact isOpen_univ
  have hKU : K' ⊆ U := by
    rintro _ ⟨x, _, rfl⟩
    cases P
    · exact x.property
    · exact mem_univ _
  let r : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hr_lim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have cutoffs (k : ℕ) :=
    lem_cap_equiv.small_smooth_cutoff hp hpn hK' hKpol
      ((Metric.isOpen_thickening (δ := r k) (E := K')).inter hU)
      (subset_inter (Metric.self_subset_thickening (hr k) K') hKU) (hr k)
  choose ψ hψ hψc hψs hψrange hψone v hv hvnorm using cutoffs
  have htest (k : ℕ) : P.IsSmoothTest Ω (ψ k) := by
    cases P
    · exact ⟨hψ k, hψc k, (hψs k).trans inter_subset_right⟩
    · exact hψ k
  choose w hw _ hwbound using fun k => hc (ψ k) (htest k)
  -- The whole-space class restricts to the class in the energy bound.
  have hnorm (k : ℕ) : ‖w k‖ ≤ r k := by
    obtain ⟨z, hz, hznorm⟩ := DT1_restrict (V := Ω) (subset_univ _) (v k)
    have hvalues : (w k).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] z.value :=
      (hw k).trans (hz.trans (ae_mono Measure.restrict_le_self (hv k))).symm
    have heq : w k = z :=
      X4_sobolev_ext (Lp.ext hvalues) (Lp.ext (sobolev_grad_ae_eq hvalues))
    rw [heq]
    exact hznorm.trans (hvnorm k)
  let I : ℕ → ℝ := fun k => ∫ᵛ x, ψ k x.val ∂<•μ
  have hIbound (k : ℕ) : ‖I k‖ ≤ |c| * r k := by
    rw [Real.norm_eq_abs]
    exact (hwbound k).trans
      ((mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hnorm k) (abs_nonneg c)))
  have hIzero : Tendsto I atTop (𝓝 0) := by
    apply squeeze_zero_norm hIbound
    simpa only [mul_zero] using hr_lim.const_mul |c|
  -- The cutoffs equal one on K and eventually vanish at each point outside K.
  have hpw (x : ↥(P.carrier Ω)) :
      Tendsto (fun k => ψ k x.val) atTop (𝓝 (K.indicator (fun _ => (1 : ℝ)) x)) := by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      have hOne (k : ℕ) : ψ k x.val = 1 := by
        obtain ⟨G, _, hKG, hG⟩ := hψone k
        exact hG (hKG ⟨x, hx, rfl⟩)
      simpa only [hOne] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    · rw [indicator_of_notMem hx]
      have hx' : x.val ∉ K' := by
        rintro ⟨y, hy, hyx⟩
        exact hx (Subtype.coe_injective hyx ▸ hy)
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hK'.isClosed.isOpen_compl x.val hx'
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hr_lim.eventually_lt_const hδ] with k hk
      symm
      apply image_eq_zero_of_notMem_tsupport
      intro hxSupp
      obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.1 (hψs k hxSupp).1
      exact hball (Metric.mem_ball.2 ((dist_comm y x.val).trans_lt (hxy.trans hk))) hy
  have : IsFiniteMeasure μ.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have hIlim : Tendsto I atTop (𝓝 (∫ᵛ x, K.indicator (fun _ => (1 : ℝ)) x ∂<•μ)) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun k => ((hψ k).continuous.comp continuous_subtype_val).aestronglyMeasurable)
      (integrable_const 1)
      (fun k => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hψrange k x.val).1]
        exact (hψrange k x.val).2)
      (Eventually.of_forall hpw)
  have hind : (∫ᵛ x, K.indicator (fun _ => (1 : ℝ)) x ∂<•μ) = μ K := by
    rw [VectorMeasure.integral_indicator_const 1 hK.isClosed.measurableSet]
    simp
  rw [← hind]
  exact tendsto_nhds_unique hIlim hIzero

private theorem measure_eq_zero_of_compact_subsets {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν] [Measure.InnerRegularCompactLTTop ν]
    {E H : Set X} (hE : MeasurableSet E) (hH : MeasurableSet H) (hNull : ν Hᶜ = 0)
    (hCompact : ∀ K ⊆ E ∩ H, IsCompact K → ν K = 0) : ν E = 0 := by
  have hInter : ν (E ∩ H) = 0 := by
    rw [(hE.inter hH).measure_eq_iSup_isCompact_of_ne_top (measure_ne_top _ _)]
    refine le_antisymm (iSup_le fun K => iSup_le fun hKsub => iSup_le fun hK => ?_) bot_le
    exact (hCompact K hKsub hK).le
  rw [← measure_inter_add_sdiff E hH, hInter,
    measure_mono_null (sdiff_subset_compl E H) hNull, add_zero]

/-- `energylem-measure#step1`.
Both Jordan parts of an energy measure vanish on every polar Borel subset of the carrier,
so its total variation does as well. -/
theorem step1 {n : ℕ} (P : Problem) (Ω : Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (_hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (μ : SignedMeasure ↥(P.carrier Ω)) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    IsEnergyMeasure P Ω hΩb p μ →
      ∀ E : Set ↥(P.carrier Ω), MeasurableSet E → IsPolar p (Subtype.val '' E) →
        μ.toJordanDecomposition.posPart E = 0 ∧ μ.toJordanDecomposition.negPart E = 0 ∧
          μ.totalVariation E = 0 := by
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  intro hμ E hE hEpol
  have : PolishSpace ↥(P.carrier Ω) := by
    cases P
    · exact Ω.isOpen.polishSpace
    · exact isClosed_closure.polishSpace
  -- The positive part is carried by Hᶜ, and the negative part by H.
  obtain ⟨H, hH, hpos, hneg⟩ := μ.toJordanDecomposition.mutuallySingular
  have hJordan (K : Set ↥(P.carrier Ω)) (hK : IsCompact K) (hKE : K ⊆ E) :
      μ.toJordanDecomposition.posPart.real K = μ.toJordanDecomposition.negPart.real K := by
    have hKpol := isPolar_mono (image_mono hKE) hEpol
    have hz := signedMeasure_compact_polar_eq_zero P Ω hΩb hp hpn μ hμ hK hKpol
    rw [μ.apply_eq_posPart_real_sub_negPart_real hK.isClosed.measurableSet] at hz
    exact sub_eq_zero.mp hz
  have hpE : μ.toJordanDecomposition.posPart E = 0 := by
    apply measure_eq_zero_of_compact_subsets hE hH.compl (by simpa only [compl_compl] using hpos)
    intro K hKsub hK
    apply (measureReal_eq_zero_iff (measure_ne_top μ.toJordanDecomposition.posPart K)).1
    rw [hJordan K hK (hKsub.trans inter_subset_left), Measure.real,
      measure_mono_null (hKsub.trans inter_subset_right) hneg, ENNReal.toReal_zero]
  have hnE : μ.toJordanDecomposition.negPart E = 0 := by
    apply measure_eq_zero_of_compact_subsets hE hH hneg
    intro K hKsub hK
    apply (measureReal_eq_zero_iff (measure_ne_top μ.toJordanDecomposition.negPart K)).1
    rw [← hJordan K hK (hKsub.trans inter_subset_left), Measure.real,
      measure_mono_null (hKsub.trans inter_subset_right) hpos, ENNReal.toReal_zero]
  exact ⟨hpE, hnE, by simp only [SignedMeasure.totalVariation, add_apply, hpE, hnE,
      add_zero]⟩

end PLaplace.Paper.energylem_measure

end
