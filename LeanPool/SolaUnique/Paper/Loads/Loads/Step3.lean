/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Loads.Loads.Step2

import LeanPool.SolaUnique.Paper.Loads.Loads.Step1
import LeanPool.SolaUnique.Paper.Loads.Loads.DiscreteExists
import LeanPool.SolaUnique.Paper.Loads.Slices.Energy
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Paper.Intro.Ssol.ExtendPairing
import LeanPool.SolaUnique.Paper.Prelim.Energylem.Stability
import LeanPool.SolaUnique.Paper.Prelim.Fieldlem.FluxContinuity
import LeanPool.SolaUnique.Library.Common.Sobolev.EnergyNorms
import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Levels.RampTests
import LeanPool.SolaUnique.Library.Sobolev.Trace.Exponents
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-! # Loads: Step3 -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace PLaplace.Paper

private theorem lp_lower_norm {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} [IsFiniteMeasure μ] {s p : ℝ} [Fact (1 ≤ s)] [Fact (1 ≤ p)]
    (hsp : s ≤ p) {v : Lp E (ENNReal.ofReal s) μ} {w : Lp E (ENNReal.ofReal p) μ}
    (hvw : v =ᵐ[μ] w) :
    ‖v‖ ≤ (μ Set.univ ^ (1 / s - 1 / p)).toReal * ‖w‖ := by
  have hs : 1 ≤ s := Fact.out
  have hp : 1 ≤ p := Fact.out
  have hx : 0 ≤ 1 / s - 1 / p := sub_nonneg.mpr (one_div_le_one_div_of_le (zero_lt_one.trans_le
      hs) hsp)
  have hc : μ Set.univ ^ (1 / s - 1 / p) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hx (measure_ne_top μ _)
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hsp)
    (Lp.aestronglyMeasurable w)
  rw [ENNReal.toReal_ofReal (zero_le_one.trans hs), ENNReal.toReal_ofReal (zero_le_one.trans
      hp)] at h
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hvw, mul_comm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top w) hc) h

private theorem lower_sobolev_map {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (s p : ℝ) [Fact (1 ≤ s)] [Fact (1 ≤ p)] (hsp : s ≤ p) :
    ∃ A : SobolevSpace Ω p →ₗ[ℝ] SobolevSpace Ω s,
      (∀ U, ‖A U‖ ≤
        (2 * ((volume.restrict (Ω : Set (Fin n → ℝ))) Set.univ ^ (1 / s - 1 / p)).toReal + 1) *
          ‖U‖) ∧
      ∀ U, (A U).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] U.value ∧
        (A U).grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] U.grad := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  choose v hv hg using DT3_lower hΩb hsp
  let A : SobolevSpace Ω p →ₗ[ℝ] SobolevSpace Ω s :=
    { toFun := v
      map_add' := fun x y => DMOP.DL1_ext_of_value hΩb <|
        (hv (x + y)).trans ((Lp.coeFn_add x.value y.value).trans
          ((Lp.coeFn_add (v x).value (v y).value).trans ((hv x).add (hv y))).symm)
      map_smul' := fun c x => DMOP.DL1_ext_of_value hΩb <|
        (hv (c • x)).trans ((Lp.coeFn_smul c x.value).trans
          ((Lp.coeFn_smul c (v x).value).trans ((hv x).fun_comp (c • ·))).symm) }
  let D : ℝ := (μ Set.univ ^ (1 / s - 1 / p)).toReal
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  refine ⟨A, fun U => ?_, fun U => ⟨hv U, hg U⟩⟩
  have hvb : ‖(A U).value‖ ≤ D * ‖U.value‖ := lp_lower_norm hsp (hv U)
  have hgb : ‖(A U).grad‖ ≤ D * ‖U.grad‖ := lp_lower_norm hsp (hg U)
  calc
    ‖A U‖ ≤ ‖(A U).value‖ + ‖(A U).grad‖ := sobolev_norm_le_add _
    _ ≤ D * ‖U.value‖ + D * ‖U.grad‖ := add_le_add hvb hgb
    _ ≤ D * ‖U‖ + D * ‖U‖ := add_le_add
      (mul_le_mul_of_nonneg_left (sobolev_norm_value_le _) hD)
      (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le (x := U.1)) hD)
    _ = (2 * D) * ‖U‖ := by ring
    _ ≤ (2 * D + 1) * ‖U‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

private theorem tendsto_low_of_selects {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {p s : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ s)] (hp : 2 < p) (hpn : p < n)
    (hs : s < sStar n p hp hpn) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {U : ℕ → SobolevSpace Ω p} {u : (Fin n → ℝ) → ℝ}
    (hU : Selects Ω hΩb p hp hpn b U u)
    {V : ℕ → SobolevSpace Ω s}
    (hv : ∀ j, (V j).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (U j).value)
    (hg : ∀ j, (V j).grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (U j).grad)
    {v : SobolevSpace Ω s} (hvu : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u) :
    Tendsto V atTop (𝓝 v) := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  obtain ⟨G, hG, _⟩ := hU
  obtain ⟨hm, hval, hgrad⟩ := hG s Fact.out hs
  obtain ⟨z, hzv, hzg⟩ := exists_sobolev_of_memSobolev_fact hm
  have hz : z = v := DMOP.DL1_ext_of_value hΩb (hzv.trans hvu.symm)
  subst z
  apply DT3_tendsto_sobolev
  · apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2
    exact hval.congr fun j => (eLpNorm_congr_ae ((hv j).sub hvu)).symm
  · apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2
    have hbound (j : ℕ) :
        eLpNorm (⇑(V j).grad - ⇑v.grad) (ENNReal.ofReal s) μ ≤
          ENNReal.ofReal (Real.sqrt n) *
            eLpNorm (fun x => WithLp.ofLp ((U j).grad x) - G x) (ENNReal.ofReal s) μ := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((Lp.aestronglyMeasurable (V j).grad).sub (Lp.aestronglyMeasurable v.grad))
      filter_upwards [hg j, hzg] with x hx hx'
      have hEq : WithLp.ofLp ((V j).grad x - v.grad x) =
          WithLp.ofLp ((U j).grad x) - G x := by rw [WithLp.ofLp_sub, hx, hx']
      change ‖(V j).grad x - v.grad x‖ ≤ _ * ‖WithLp.ofLp ((U j).grad x) - G x‖
      rw [← hEq, norm_ofLp_eq_len]
      exact len_le_sqrt_mul_norm _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => zero_le) hbound
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul hgrad (Or.inr ENNReal.ofReal_ne_top)

private theorem strong_value_and_gradient {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {s p : ℝ} [Fact (1 ≤ s)] [Fact (1 ≤ p)]
    {U : ℕ → SobolevSpace Ω p} {V : ℕ → SobolevSpace Ω s} {v : SobolevSpace Ω s}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hv : ∀ j, (V j).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (U j).value)
    (hg : ∀ j, (V j).grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (U j).grad)
    (hvu : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u)
    (hvg : (fun x => WithLp.ofLp (v.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] G)
    (hlim : Tendsto V atTop (𝓝 v)) :
    MemSobolev Ω s Fact.out u G ∧
      Tendsto (fun j => eLpNorm (fun x => (U j).value x - u x) (ENNReal.ofReal s)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun x => WithLp.ofLp ((U j).grad x) - G x) (ENNReal.ofReal s)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0) := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  obtain ⟨hvalue, hgradient, hweak⟩ := memSobolev_of_sobolevSpace v
  refine ⟨⟨hvalue.ae_eq hvu, hgradient.ae_eq hvg,
    hasWeakGradient_congr_components hvu (fun i => hvg.fun_comp (· i)) hweak⟩, ?_, ?_⟩
  · have hl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 (DT3_tendsto_value hlim)
    exact hl.congr fun j => eLpNorm_congr_ae ((hv j).sub hvu)
  · have hl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 (DT3_tendsto_grad hlim)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => zero_le)
        fun j => ?_
    have he : (fun x => WithLp.ofLp ((V j).grad x - v.grad x)) =ᵐ[μ]
        fun x => WithLp.ofLp ((U j).grad x) - G x := by
      filter_upwards [hg j, hvg] with x hx hx'
      rw [WithLp.ofLp_sub, hx, hx']
    rw [← eLpNorm_congr_ae he]
    apply eLpNorm_mono_ae
      ((PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable (V j).grad).sub (Lp.aestronglyMeasurable v.grad)))
    exact ae_of_all _ fun x => (norm_le_len (WithLp.ofLp ((V j).grad x - v.grad x))).trans_eq
      (norm_ofLp_eq_len _).symm

private theorem approximate_limits {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (w x₀ : ℕ → E) (d : ℕ → ℝ) (hd : Tendsto d atTop (𝓝 0))
    (h₀ : ∀ l ε, 0 < ε → ∀ᶠ j in atTop, dist (x₀ j) (w l) < d l + ε) :
    ∃ u : E, Tendsto w atTop (𝓝 u) ∧
      ∀ x : ℕ → E, (∀ l ε, 0 < ε → ∀ᶠ j in atTop, dist (x j) (w l) < d l + ε) →
        Tendsto x atTop (𝓝 u) := by
  have hC : CauchySeq w := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hd.eventually_lt_const (show 0 < ε / 4 by positivity))
    refine ⟨N, fun l hl k hk => ?_⟩
    obtain ⟨j, hjl, hjk⟩ := ((h₀ l (ε / 4) (by positivity)).and
      (h₀ k (ε / 4) (by positivity))).exists
    have htri := dist_triangle (w l) (x₀ j) (w k)
    rw [dist_comm (w l) (x₀ j)] at htri
    linarith [hN l hl, hN k hk]
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨u, hu, fun x hx => Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  have hdε := hd.eventually_lt_const (show 0 < ε / 3 by positivity)
  have hwε := Metric.tendsto_nhds.1 hu (ε / 3) (by positivity)
  obtain ⟨l, hl, hw⟩ := (hdε.and hwε).exists
  filter_upwards [hx l (ε / 3) (by positivity)] with j hj
  linarith [dist_triangle (x j) (w l) u]

private theorem extended_limsup_of_near {x : ℕ → ℝ} {d : ℝ}
    (h : ∀ ε > 0, ∀ᶠ j in atTop, x j < d + ε) :
    atTop.limsup (fun j => ENNReal.ofReal (x j)) ≤ ENNReal.ofReal d := by
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun j => ENNReal.ofReal (d + ε j)) atTop (𝓝 (ENNReal.ofReal d)) :=
    (ENNReal.continuous_ofReal.tendsto d).comp (by simpa only [add_zero] using ht.const_add d)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun j =>
    limsup_le_of_le (by isBoundedDefault)
      ((h (ε j) (hε j)).mono fun _ hj => ENNReal.ofReal_le_ofReal hj.le)

private theorem selects_of_strong_jets {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)]
    (hp : 2 < p) (hpn : p < n) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : IsCenteredField Ω p hp hpn b)
    {U : ℕ → SobolevSpace Ω p} {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hU : ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
      MemSobolev Ω s hs u G ∧
        Tendsto (fun j => eLpNorm (fun x => (U j).value x - u x) (ENNReal.ofReal s)
          (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (fun x => WithLp.ofLp ((U j).grad x) - G x) (ENNReal.ofReal s)
          (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0)) :
    Selects Ω hΩb p hp hpn b U u := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  refine ⟨G, hU, fun q hq hqn => ?_⟩
  let r := (p - 1) * q
  have hp₁ : 1 < p - 1 := by linarith
  have hr₀ : p - 1 ≤ r := le_mul_of_one_le_right (zero_le_one.trans hp₁.le) hq
  have hr₁ : 1 ≤ r := hp₁.le.trans hr₀
  have hr : r < sStar n p hp hpn := by
    change (p - 1) * q < (n : ℝ) * (p - 1) / ((n : ℝ) - 1)
    rw [mul_comm (n : ℝ), mul_div_assoc]
    exact mul_lt_mul_of_pos_left hqn (zero_lt_one.trans hp₁)
  have hrp := hr.trans (sStar_spec n p hp hpn).2
  obtain ⟨hmem, _, hlim⟩ := hU r hr₁ hr
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let Gs (j : ℕ) (x : Fin n → ℝ) := WithLp.ofLp ((U j).grad x)
  have hj (j : ℕ) : MemLp (fun x => WithLp.toLp 2 (Gs j x)) (ENNReal.ofReal r) μ := by
    simpa only [Gs, WithLp.toLp_ofLp] using (Lp.memLp (U j).grad).mono_exponent
      (ENNReal.ofReal_le_ofReal hrp.le)
  have hG : MemLp (fun x => WithLp.toLp 2 (G x)) (ENNReal.ofReal r) μ :=
    e.symm.toContinuousLinearMap.comp_memLp' hmem.2.1
  have hle (j : ℕ) :
      eLpNorm (fun x => WithLp.toLp 2 (Gs j x) - WithLp.toLp 2 (G x)) (ENNReal.ofReal r) μ ≤
        ENNReal.ofReal (Real.sqrt n) * eLpNorm (fun x => Gs j x - G x) (ENNReal.ofReal r) μ := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hj j).sub hG).aestronglyMeasurable
      (ae_of_all _ fun x => ?_) _
    change ‖WithLp.toLp 2 (Gs j x) - WithLp.toLp 2 (G x)‖ ≤ _ * ‖Gs j x - G x‖
    rw [← WithLp.toLp_sub, norm_toLp_eq_len]
    exact len_le_sqrt_mul_norm _
  have hlimE : Tendsto (fun j =>
      eLpNorm (fun x => WithLp.toLp 2 (Gs j x) - WithLp.toLp 2 (G x)) (ENNReal.ofReal r) μ)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hle
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.ofReal_ne_top)
  obtain ⟨hB, hBg, hBlim⟩ := fieldlem.flux_continuity p hp hpn Ω b hb r hr₀ Ω
    Set.Subset.rfl Ω.isOpen.measurableSet.nullMeasurableSet Gs G hj hG hlimE
  have hrq : r / (p - 1) = q := by
    dsimp [r]
    exact mul_div_cancel_left₀ q (by linarith)
  rw [hrq] at hB hBg hBlim
  have hl (j : ℕ) : MemLp (fun x => b x (Gs j x)) (ENNReal.ofReal q) μ :=
    e.toContinuousLinearMap.comp_memLp' (hB j)
  have hu : MemLp (fun x => b x (G x)) (ENNReal.ofReal q) μ :=
    e.toContinuousLinearMap.comp_memLp' hBg
  refine ⟨hl, hu, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBlim (fun _ =>
      zero_le)
      (fun j => ?_)⟩
  refine eLpNorm_mono_ae ((hl j).sub hu).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  change ‖b x (Gs j x) - b x (G x)‖ ≤ ‖WithLp.toLp 2 (b x (Gs j x)) - WithLp.toLp 2 (b x (G x))‖
  rw [← WithLp.toLp_sub, norm_toLp_eq_len]
  exact norm_le_len _

private theorem dual_norm_sub_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F H : E →L[ℝ] ℝ) : ‖F - H‖ = ‖H - F‖ :=
  norm_sub_rev F H

private theorem load_correction_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L F H : E →L[ℝ] ℝ) (Ls : ℕ → E →L[ℝ] ℝ) (a : ℕ → ℝ)
    (hLs : Tendsto Ls atTop (𝓝 L)) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun j => ‖Ls j - (F + a j • H)‖) atTop (𝓝 ‖L - F‖) := by
  have hF : Tendsto (fun j => F + a j • H) atTop (𝓝 F) := by
    simpa only [zero_smul, add_zero] using
      (tendsto_const_nhds (x := F)).add (ha.smul (tendsto_const_nhds (x := H)))
  exact (hLs.sub hF).norm

private theorem load_pairing_add_smul {n : ℕ}
    {P : Problem} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)]
    {σ η : SignedMeasure ↥(P.carrier Ω)} {F H : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ}
    (hF : IsEnergyPairing P Ω hΩb hΩL p σ F) (hH : IsEnergyPairing P Ω hΩb hΩL p η H)
    (a : ℝ) : IsEnergyPairing P Ω hΩb hΩL p (σ + a • η) (F + a • H) := by
  intro φ hφ
  obtain ⟨v, hv, hσ, hFv⟩ := hF φ hφ
  obtain ⟨w, hw, hη, hHw⟩ := hH φ hφ
  have heq : w = v := Subtype.ext (DMOP.DL1_ext_of_value hΩb (hw.trans hv.symm))
  subst w
  have hi := hη.smul_vectorMeasure a
  refine ⟨v, hv, hσ.add_vectorMeasure hi, ?_⟩
  rw [VectorMeasure.integral_add_vectorMeasure hσ hi, VectorMeasure.integral_smul_vectorMeasure,
    add_apply, smul_apply, hFv, hHw]

private def SameLoadBoundary {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (U W : SobolevSpace Ω p) : Prop :=
  match P with
  | .dirichlet => (Submodule.Quotient.mk W : TraceSpace Ω hΩb hΩL p) = Submodule.Quotient.mk U
  | .neumann => (∫ x in (Ω : Set (Fin n → ℝ)), U.value x) = 0 ∧
      (∫ x in (Ω : Set (Fin n → ℝ)), W.value x) = 0

private def HasAuxiliaryComparison {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (c : ℝ) : Prop :=
  ∀ (μ η : SignedMeasure ↥(P.carrier Ω)), IsEnergyMeasure P Ω hΩb p (μ + η) →
  ∀ (L F : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ), IsEnergyPairing P Ω hΩb hΩL p η F →
  ∀ (U W : SobolevSpace Ω p),
    SatisfiesEnergyEquation P Ω hΩb hΩL p b μ L U →
    SatisfiesEnergyEquation P Ω hΩb hΩL p b (μ + η) 0 W →
    SameLoadBoundary P Ω hΩb hΩL p U W →
    ‖U - W‖ ^ (p - 1) ≤ c * ‖L - F‖

private theorem uniform_auxiliary_comparison {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (ν : ℝ) (hν : 0 < ν) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (P : Problem) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
        (Λ : ℝ), SatisfiesCenteredStructure Ω p hp hpn ν Λ b →
        HasAuxiliaryComparison P Ω hΩb hΩL p b c := by
  obtain ⟨c, hc, hstability⟩ := energylem.stability Ω hΩb hΩc hΩL p hp hpn ν hν
  refine ⟨c, hc, fun P b Λ hb μ η henergy L F hF U W hU hW hboundary => ?_⟩
  have hνΛ : ν < Λ + 1 := by linarith [hb.2.2.1, hb.2.2.2.1]
  have hgrowth : SatisfiesGrowth Ω p hp hpn ν (Λ + 1) hν hνΛ b := by
    filter_upwards [hb.2.2.2.2] with x hx z z₁ z₂
    have hz : 0 ≤ len z ^ (p - 1) := by rw [← norm_toLp_eq_len]; exact Real.rpow_nonneg
        (norm_nonneg _) _
    exact ⟨(hx z z₁ z₂).1.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (le_add_of_nonneg_left zero_le_one) hz (by linarith [hb.2.2.2.1])), (hx z z₁ z₂).2⟩
  obtain ⟨hd, hn⟩ := hstability (Λ + 1) hνΛ b hb.1 hgrowth
  obtain ⟨M, hM, hUeq⟩ := hU
  obtain ⟨N, hN, hWeq⟩ := hW
  obtain ⟨K, _, hK⟩ := ssol.extend_pairing P Ω hΩb hΩc hΩL p hp hpn (μ + η) henergy
  have hMF : IsEnergyPairing P Ω hΩb hΩL p (μ + η) (M + F) := by
    simpa only [one_smul] using load_pairing_add_smul hM hF 1
  have he : N = M + F := (hK _ hN).trans (hK _ hMF).symm
  subst N
  have hcancel : (M + L) - (M + F) = L - F :=
    ContinuousLinearMap.ext fun φ => by
      change (M φ + L φ) - (M φ + F φ) = L φ - F φ
      exact add_sub_add_left_eq_sub _ _ _
  rw [← hcancel]
  cases P with
  | dirichlet =>
    exact hd (M + L) (M + F) U W (fun φ => (hUeq φ).2)
      (fun φ => by simpa only [zero_apply, add_zero] using (hWeq φ).2) hboundary.symm
  | neumann =>
    exact hn (M + L) (M + F) U W (fun φ => (hUeq φ).2)
      (fun φ => by simpa only [zero_apply, add_zero] using (hWeq φ).2) hboundary.1 hboundary.2

private theorem comparison_at_exponent {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {p s : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ s)] (hp : 2 < p) (hpn : p < n)
    (hs : s < sStar n p hp hpn) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    {I : Type*} (i₀ : I) (U : I → ℕ → SobolevSpace Ω p)
    (w : ℕ → ((Fin n → ℝ) → ℝ))
    (e : ℕ → ℝ) (e' : I → ℕ → ℕ → ℝ)
    (he : ∀ l, 0 ≤ e l) (helim : Tendsto e atTop (𝓝 0)) {c : ℝ} (hc : 0 < c)
    (hconv : ∀ i l, Tendsto (e' i l) atTop (𝓝 (e l)))
    (hW : ∀ i l, ∃ W : ℕ → SobolevSpace Ω p,
      Selects Ω hΩb p hp hpn b W (w l) ∧
      ∀ j, ‖U i j - W j‖ ^ (p - 1) ≤ c * e' i l j) :
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    let Cs := (2 * (μ Set.univ ^ (1 / s - 1 / p)).toReal + 1) * c ^ (p - 1)⁻¹
    ∃ (A : SobolevSpace Ω p →ₗ[ℝ] SobolevSpace Ω s)
      (ws : ℕ → SobolevSpace Ω s) (v : SobolevSpace Ω s),
      (∀ Z, (A Z).value =ᵐ[μ] Z.value ∧ (A Z).grad =ᵐ[μ] Z.grad) ∧
      (∀ l, (ws l).value =ᵐ[μ] w l) ∧ Tendsto ws atTop (𝓝 v) ∧
      ∀ i, Tendsto (fun j => A (U i j)) atTop (𝓝 v) ∧
        ∀ l, atTop.limsup (fun j => ‖A (U i j) - ws l‖ₑ) ≤
          ENNReal.ofReal (Cs * (e l) ^ (p - 1)⁻¹) := by
  intro μ Cs
  have hp₁ : 0 < p - 1 := sub_pos.2 (one_lt_two.trans hp)
  have hr : 0 < (p - 1)⁻¹ := inv_pos.2 hp₁
  obtain ⟨A, hA, hAc⟩ := lower_sobolev_map Ω hΩb s p (hs.trans (sStar_spec n p hp hpn).2).le
  let K := 2 * (μ Set.univ ^ (1 / s - 1 / p)).toReal + 1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hw (l : ℕ) : ∃ Z : SobolevSpace Ω s, Z.value =ᵐ[μ] w l := by
    obtain ⟨W, ⟨G, hG, _⟩, _⟩ := hW i₀ l
    obtain ⟨Z, hv, _⟩ := exists_sobolev_of_memSobolev_fact (hG s Fact.out hs).1
    exact ⟨Z, hv⟩
  choose ws hws using hw
  let d (l : ℕ) := Cs * (e l) ^ (p - 1)⁻¹
  have hd : Tendsto d atTop (𝓝 0) := by
    have ht := ((Real.continuousAt_rpow_const (x := 0) (q := (p - 1)⁻¹))
      (Or.inr hr.le)).tendsto.comp helim
    simpa only [d, Function.comp_apply, Real.zero_rpow hr.ne', mul_zero] using ht.const_mul Cs
  have near (i : I) (l : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ j in atTop, dist (A (U i j)) (ws l) < d l + ε := by
    obtain ⟨W, hselect, hcompare⟩ := hW i l
    have hWlim := tendsto_low_of_selects hΩb hp hpn hs hselect
      (fun j => (hAc (W j)).1) (fun j => (hAc (W j)).2) (hws l)
    have hdistlim : Tendsto (fun j => dist (A (W j)) (ws l)) atTop (𝓝 0) := by
      simpa only [dist_self] using hWlim.dist (tendsto_const_nhds (x := ws l))
    have ho (j : ℕ) : 0 ≤ c * e' i l j :=
      (Real.rpow_nonneg (norm_nonneg _) _).trans (hcompare j)
    have hroot (j : ℕ) : ‖U i j - W j‖ ≤ (c * e' i l j) ^ (p - 1)⁻¹ :=
      (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (ho j) hp₁).2 (hcompare j)
    have hu : Tendsto (fun j => K * (c * e' i l j) ^ (p - 1)⁻¹) atTop (𝓝 (d l)) := by
      have h := (hconv i l).const_mul c
      have hh := ((Real.continuousAt_rpow_const (x := c * e l) (q := (p - 1)⁻¹))
        (Or.inr hr.le)).tendsto.comp h
      simpa only [d, Cs, K, Function.comp_apply, Real.mul_rpow hc.le (he l), mul_assoc] using
          hh.const_mul K
    have ht := hu.add hdistlim
    rw [add_zero] at ht
    filter_upwards [ht.eventually_lt_const (lt_add_of_pos_right _ hε)] with j hj
    refine lt_of_le_of_lt (dist_triangle _ (A (W j)) _) ?_
    have hleft : dist (A (U i j)) (A (W j)) ≤ K * (c * e' i l j) ^ (p - 1)⁻¹ := by
      rw [dist_eq_norm, ← map_sub]
      exact (hA _).trans (mul_le_mul_of_nonneg_left (hroot j) hK)
    exact (add_le_add_left hleft _).trans_lt hj
  obtain ⟨v, hlim, hUlim⟩ := approximate_limits ws (fun j => A (U i₀ j)) d hd (near i₀)
  refine ⟨A, ws, v, hAc, hws, hlim, fun i => ⟨hUlim _ (near i), fun l => ?_⟩⟩
  simp only [← ofReal_norm]
  exact extended_limsup_of_near (fun ε hε => by
    simpa only [dist_eq_norm] using near i l ε hε)

private theorem normalize_auxiliary_limit {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    {p : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ (1 : ℝ))]
    (P : Problem) (g : PrescribedTrace P Ω hΩb hΩL p)
    (ws : ℕ → SobolevSpace Ω 1) (v : SobolevSpace Ω 1)
    (hlim : Tendsto ws atTop (𝓝 v))
    (w : ℕ → ((Fin n → ℝ) → ℝ))
    (hw : ∀ l, (ws l).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w l) :
    let Normalized : ((Fin n → ℝ) → ℝ) → Prop := match P, g with
      | .dirichlet, g => fun u => ∀ G : SobolevSpace Ω p, Submodule.Quotient.mk G = g →
          ∃ z : ↥(zeroTraceSubspace Ω 1),
            (z : SobolevSpace Ω 1).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
              fun x => u x - G.value x
      | .neumann, _ => fun u => ∫ x in (Ω : Set (Fin n → ℝ)), u x = 0
    (∀ l, Normalized (w l)) → Normalized v.value := by
  intro Normalized hn
  cases P with
  | dirichlet =>
    intro G hG
    obtain ⟨G', hGv, _⟩ := DT3_lower hΩb (show 1 ≤ p from Fact.out) G
    have hZ (l : ℕ) : ws l - G' ∈ zeroTraceSubspace Ω 1 := by
      obtain ⟨z, hz⟩ := hn l G hG
      have he := (Lp.coeFn_sub (ws l).value G'.value).trans ((hw l).sub hGv)
      have heq : ws l - G' = (z : SobolevSpace Ω 1) :=
        DMOP.DL1_ext_of_value hΩb (he.trans hz.symm)
      rw [heq]
      exact z.property
    have hz : v - G' ∈ zeroTraceSubspace Ω 1 :=
      (zeroTraceSubspace_isClosed Ω 1).mem_of_tendsto (hlim.sub_const G') (Eventually.of_forall hZ)
    exact ⟨⟨v - G', hz⟩, (Lp.coeFn_sub v.value G'.value).trans (Filter.EventuallyEq.rfl.sub hGv)⟩
  | neumann =>
    have hvlim := DT3_tendsto_value hlim
    have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hvlim
    have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
    have hLp' : Tendsto (fun j => eLpNorm ((⇑(ws j).value : (Fin n → ℝ) → ℝ) - ⇑v.value) 1
        (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_one] using hLp
    have ht := tendsto_integral_of_L1' (⇑v.value)
      (Eventually.of_forall fun l => (Lp.memLp (ws l).value).integrable
        (ENNReal.one_le_ofReal.2 le_rfl)) hLp'
    have hzero (l : ℕ) : ∫ x in (Ω : Set (Fin n → ℝ)), (ws l).value x = 0 :=
      (integral_congr_ae (hw l)).trans (hn l)
    have hlim0 : Tendsto (fun l => ∫ x in (Ω : Set (Fin n → ℝ)), (ws l).value x) atTop (𝓝 0) :=
      tendsto_const_nhds.congr (fun l => (hzero l).symm)
    exact tendsto_nhds_unique ht hlim0

private abbrev IsLoadBalanced {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (lam : SignedMeasure ↥(P.carrier Ω))
    (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) : Prop :=
  match P, lam, L with
  | .dirichlet, _, _ => True
  | .neumann, lam, L => IsNeumannBalanced Ω hΩb p lam L

private abbrev IsLoadApproximation {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (lam : SignedMeasure ↥(P.carrier Ω)) (g : PrescribedTrace P Ω hΩb hΩL p)
    (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (μs : ℕ → SignedMeasure ↥(P.carrier Ω)) (Ls : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (U : ℕ → SobolevSpace Ω p) : Prop :=
  match P, lam, g, L, μs, Ls with
  | .dirichlet, lam, g, L, μs, Ls => ∃ gs : ℕ → TraceSpace Ω hΩb hΩL p,
      IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p b lam L g μs Ls gs U
  | .neumann, lam, _, L, μs, Ls => IsStrictEnergyApproximationNeumann Ω hΩb hΩL p b lam L μs Ls U

private theorem fixed_strict_approximation {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (P : Problem)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (lam : SignedMeasure ↥(P.carrier Ω)) (g : PrescribedTrace P Ω hΩb hΩL p)
    (ℒ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) :
    IsLoadBalanced P Ω hΩb p lam ℒ →
    ∃ (μs : ℕ → SignedMeasure ↥(P.carrier Ω)) (U : ℕ → SobolevSpace Ω p),
      IsLoadApproximation P Ω hΩb hΩL p b lam g ℒ μs (fun _ => ℒ) U := by
  intro hbal
  let h (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hh (j : ℕ) : 0 < h j := by dsimp [h]; positivity
  have ht : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let μs (j : ℕ) :=
    (volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
      (fun x => (smoothMeasureDiscretization Ω hΩb (h j) (hh j)).1 P lam (x : Fin n → ℝ))
  cases P with
  | dirichlet =>
    have he := prop_loads.discrete_exists Ω hΩb hΩc hΩL p hp hpn .dirichlet b hb lam g ℒ hbal
    choose U hU using fun j => he.1 (h j) (hh j)
    exact ⟨μs, U, fun _ => g, he.2 h hh ht U hU⟩
  | neumann =>
    have he := prop_loads.discrete_exists Ω hΩb hΩc hΩL p hp hpn .neumann b hb lam g ℒ hbal
    choose U hU using fun j => he.1 (h j) (hh j)
    exact ⟨μs, U, he.2 h hh ht U hU⟩

private noncomputable abbrev sliceCorrection {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens
    (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (L F : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) : ℝ :=
  match P, L, F with
  | .dirichlet, _, _ => 0
  | .neumann, L, F => (F - L) ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩

private abbrev IsLoadNormalized {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] [Fact (1 ≤ (1 : ℝ))]
    (g : PrescribedTrace P Ω hΩb hΩL p) (u : (Fin n → ℝ) → ℝ) : Prop :=
  match P, g with
  | .dirichlet, g => ∀ G : SobolevSpace Ω p, Submodule.Quotient.mk G = g →
      ∃ z : ↥(zeroTraceSubspace Ω 1),
        (z : SobolevSpace Ω 1).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          fun x => u x - G.value x
  | .neumann, _ => ∫ x in (Ω : Set (Fin n → ℝ)), u x = 0

private theorem correction_tendsto_zero {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n
    → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (Ls : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (hLs : Tendsto Ls atTop (𝓝 L)) :
    Tendsto (fun j => sliceCorrection P Ω hΩb p L (Ls j)) atTop (𝓝 0) := by
  cases P with
  | dirichlet => exact tendsto_const_nhds
  | neumann =>
    let e : ↥(Problem.neumann.testSubmodule Ω p) := ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩
    have he : Continuous (fun F : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ => F e) :=
      continuous_eval_const e
    change Tendsto (fun j => (Ls j - L) e) atTop (𝓝 0)
    simpa only [Function.comp_apply, sub_apply, sub_self] using ((he.tendsto L).comp
        hLs).sub_const (L e)

private theorem approximation_equations {n : ℕ} {P : Problem}
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)]
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {lam : SignedMeasure ↥(P.carrier Ω)} {g : PrescribedTrace P Ω hΩb hΩL p}
    {L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ}
    {μs : ℕ → SignedMeasure ↥(P.carrier Ω)} {Ls : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ}
    {U : ℕ → SobolevSpace Ω p}
    (h : IsLoadApproximation P Ω hΩb hΩL p b lam g L μs Ls U) :
    Tendsto Ls atTop (𝓝 L) ∧ ∀ j, SatisfiesEnergyEquation P Ω hΩb hΩL p b (μs j) (Ls j) (U j) := by
  cases P with
  | dirichlet =>
    obtain ⟨_, _, hU, _, hlim, _⟩ := h
    exact ⟨hlim, fun j => (hU j).1⟩
  | neumann => exact ⟨h.2.2.2.1, h.2.1⟩

private structure PureAuxiliaries {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] [Fact (1 ≤ (1 : ℝ))]
    (hp : 2 < p) (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (lam : SignedMeasure ↥(P.carrier Ω)) (g : PrescribedTrace P Ω hΩb hΩL p)
    (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) where
  initial : SignedMeasure ↥(P.carrier Ω)
  slices : ℕ → SignedMeasure ↥(P.carrier Ω)
  initialPairing : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ
  pairings : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ
  limits : ℕ → ((Fin n → ℝ) → ℝ)
  initialEnergy : IsEnergyPairing P Ω hΩb hΩL p initial initialPairing
  sliceEnergy : ∀ l, IsEnergyPairing P Ω hΩb hΩL p (slices l) (pairings l)
  pairingLimit : Tendsto (fun l => ‖pairings l - L‖) atTop (𝓝 0)
  normalized : ∀ l, IsLoadNormalized P Ω hΩb hΩL p g (limits l)
  solves : ∀ μs Ls U, IsLoadApproximation P Ω hΩb hΩL p b lam g L μs Ls U →
    ∀ l,
      let σs (j : ℕ) := μs j + (slices l + sliceCorrection P Ω hΩb p L (Ls j) • initial)
      ∃ W : ℕ → SobolevSpace Ω p, Selects Ω hΩb p hp hpn b W (limits l) ∧
        ∀ j, IsEnergyMeasure P Ω hΩb p (σs j) ∧
          SatisfiesEnergyEquation P Ω hΩb hΩL p b (σs j) 0 (W j) ∧
          SameLoadBoundary P Ω hΩb hΩL p (U j) (W j)

private theorem choose_pure_auxiliaries {n : ℕ} [NeZero n] (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (P : Problem)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (lam : SignedMeasure ↥(P.carrier Ω)) (g : PrescribedTrace P Ω hΩb hΩL p)
    (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) :
    letI : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
    IsLoadBalanced P Ω hΩb p lam L →
    Nonempty (PureAuxiliaries P Ω hΩb hΩL p hp hpn b lam g L) := by
  intro hbal
  let : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
  obtain ⟨T, hTd, hT, ⟨γ₀, hγ₀, _, hmass₀⟩, γ, hγ, hpair, hlim, hmass, _, hTV⟩ :=
    prop_loads.step1 Ω hΩb hΩc hΩL p hp hpn P lam L
  choose F hF using hpair
  obtain ⟨henergy, _⟩ := lem_slices.energy P Ω hΩb hΩc hΩL p hp hpn lam.totalVariation T hTd hT
  obtain ⟨F₀, hF₀, _⟩ := ssol.extend_pairing P Ω hΩb hΩc hΩL p hp hpn γ₀ (henergy P _ hγ₀)
  have he := prop_loads.step2 Ω hΩb hΩc hΩL p hp hpn P b hb lam g L T hTd hT γ₀ γ hγ₀ hmass₀ hγ
    (by cases P <;> exact hmass) hTV (by cases P <;> exact hbal)
  choose w hnorm haux using he
  refine ⟨{ initial := γ₀
            slices := γ
            initialPairing := F₀
            pairings := F
            limits := w
            initialEnergy := hF₀
            sliceEnergy := hF
            pairingLimit := hlim F hF
            normalized := ?_
            solves := ?_ }⟩
  · intro l
    cases P <;> exact hnorm l
  intro μs Ls U hU l σs
  have ha := haux l μs Ls U (by cases P <;> exact hU)
  cases P with
  | dirichlet =>
    obtain ⟨henergy, _, _, _, W, hW, hw⟩ := ha
    exact ⟨W, hw, fun j => ⟨henergy j, (hW j).1, (hW j).2⟩⟩
  | neumann =>
    obtain ⟨henergy, _, _, _, W, hW, hw⟩ := ha
    exact ⟨W, hw, fun j => ⟨henergy j, (hW j).1, hU.2.2.2.2.2 j, (hW j).2⟩⟩

private theorem compare_auxiliary_runs {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] [Fact (1 ≤ (1 : ℝ))] (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (lam : SignedMeasure ↥(P.carrier Ω)) (g : PrescribedTrace P Ω hΩb hΩL p)
    (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (D : PureAuxiliaries P Ω hΩb hΩL p hp hpn b lam g L)
    (c : ℝ) (hcomp : HasAuxiliaryComparison P Ω hΩb hΩL p b c)
    (μs : ℕ → SignedMeasure ↥(P.carrier Ω)) (Ls : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (U : ℕ → SobolevSpace Ω p) (hU : IsLoadApproximation P Ω hΩb hΩL p b lam g L μs Ls U)
    (l : ℕ) :
    let a (j : ℕ) := sliceCorrection P Ω hΩb p L (Ls j)
    Tendsto (fun j => ‖Ls j - (D.pairings l + a j • D.initialPairing)‖)
      atTop (𝓝 ‖L - D.pairings l‖) ∧
    ∃ W : ℕ → SobolevSpace Ω p, Selects Ω hΩb p hp hpn b W (D.limits l) ∧
      ∀ j, ‖U j - W j‖ ^ (p - 1) ≤ c * ‖Ls j - (D.pairings l + a j • D.initialPairing)‖ := by
  intro a
  obtain ⟨hLs, heq⟩ :=
    @approximation_equations n P Ω hΩb hΩL p ‹Fact (1 ≤ p)› b lam g L μs Ls U hU
  let nV : NormedSpace ℝ ↥(P.testSubmodule Ω p) :=
    Submodule.normedSpace (𝕜 := ℝ) (P.testSubmodule Ω p)
  refine ⟨@load_correction_limit ↥(P.testSubmodule Ω p) _ nV L (D.pairings l) D.initialPairing
      Ls a hLs
    (correction_tendsto_zero P Ω hΩb p L Ls hLs), ?_⟩
  obtain ⟨W, hw, hW⟩ := D.solves μs Ls U hU l
  refine ⟨W, hw, fun j => ?_⟩
  have h := hW j
  exact hcomp (μs j) (D.slices l + a j • D.initial) h.1 (Ls j) (D.pairings l + a j •
      D.initialPairing)
    (load_pairing_add_smul (D.sliceEnergy l) D.initialEnergy (a j)) (U j) (W j) (heq j) h.2.1 h.2.2

private theorem limits_at_two_exponents {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {s p : ℝ} [Fact (1 ≤ s)] [Fact (1 ≤ p)] [Fact (1 ≤ (1 : ℝ))]
    (X : ℕ → SobolevSpace Ω p) {Vs : ℕ → SobolevSpace Ω s} {V₁ : ℕ → SobolevSpace Ω 1}
    (hs : ∀ j, (Vs j).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (X j).value)
    (h₁ : ∀ j, (V₁ j).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (X j).value)
    {vs : SobolevSpace Ω s} {v₁ : SobolevSpace Ω 1}
    (hl : Tendsto Vs atTop (𝓝 vs)) (hl₁ : Tendsto V₁ atTop (𝓝 v₁)) :
    vs.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v₁.value ∧
      vs.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v₁.grad := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  obtain ⟨z, hzv, _⟩ := DT3_lower hΩb (show 1 ≤ s from Fact.out) vs
  have ht := DT3_tendsto_Lp (ENNReal.ofReal_le_ofReal (show 1 ≤ s from Fact.out))
    (fun j => (h₁ j).trans (hs j).symm) hzv (DT3_tendsto_value hl)
  have he : z.value = v₁.value := tendsto_nhds_unique ht (DT3_tendsto_value hl₁)
  have hv : vs.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v₁.value :=
    hzv.symm.trans (by rw [he])
  exact ⟨hv, DT3_grad_ae_eq hΩb vs v₁ hv⟩

private theorem common_auxiliary_limit {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (P : Problem)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (hb : IsCenteredField Ω p hp hpn b)
    (g : PrescribedTrace P Ω hΩb hΩL p)
    {I : Type*} (i₀ : I) (U : I → ℕ → SobolevSpace Ω p)
    (w : ℕ → ((Fin n → ℝ) → ℝ))
    (e : ℕ → ℝ) (e' : I → ℕ → ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (he : ∀ l, 0 ≤ e l) (helim : Tendsto e atTop (𝓝 0))
    (hconv : ∀ i l, Tendsto (e' i l) atTop (𝓝 (e l)))
    (hW : ∀ i l, ∃ W : ℕ → SobolevSpace Ω p,
      Selects Ω hΩb p hp hpn b W (w l) ∧
      ∀ j, ‖U i j - W j‖ ^ (p - 1) ≤ c * e' i l j) :
    letI : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    let C (s : ℝ) := (2 * (μ Set.univ ^ (1 / s - 1 / p)).toReal + 1) * c ^ (p - 1)⁻¹
    (∀ l, IsLoadNormalized P Ω hΩb hΩL p g (w l)) →
    ∃ u : (Fin n → ℝ) → ℝ,
      (∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
        letI : Fact (1 ≤ s) := ⟨hs⟩
        ∃ (A : SobolevSpace Ω p →ₗ[ℝ] SobolevSpace Ω s)
          (ws : ℕ → SobolevSpace Ω s) (v : SobolevSpace Ω s),
          (∀ Z, (A Z).value =ᵐ[μ] Z.value ∧ (A Z).grad =ᵐ[μ] Z.grad) ∧
          (∀ l, (ws l).value =ᵐ[μ] w l) ∧ v.value =ᵐ[μ] u ∧ Tendsto ws atTop (𝓝 v) ∧
          ∀ i, ∀ l, atTop.limsup (fun j => ‖A (U i j) - ws l‖ₑ) ≤
            ENNReal.ofReal (C s * (e l) ^ (p - 1)⁻¹)) ∧
      (∀ i, Selects Ω hΩb p hp hpn b (U i) u) ∧ IsLoadNormalized P Ω hΩb hΩL p g u := by
  intro μ C hn
  let : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
  have hall (s : ℝ) (hs : 1 ≤ s) (hs' : s < sStar n p hp hpn) :=
    @comparison_at_exponent n Ω hΩb p s ‹Fact (1 ≤ p)› ⟨hs⟩ hp hpn hs' b I i₀ U w
      e e' he helim c hc hconv hW
  choose A ws v hA hws hlim hU using hall
  have h1 : 1 < sStar n p hp hpn := (by linarith : 1 < p - 1).trans (sStar_spec n p hp hpn).1
  let v₁ := v 1 le_rfl h1
  let G (x : Fin n → ℝ) := WithLp.ofLp (v₁.grad x)
  have hjet (s : ℝ) (hs : 1 ≤ s) (hs' : s < sStar n p hp hpn) :=
    @limits_at_two_exponents n Ω hΩb s p ⟨hs⟩ ‹Fact (1 ≤ p)› ⟨le_rfl⟩ (U i₀) _ _
      (fun j => (hA s hs hs' (U i₀ j)).1) (fun j => (hA 1 le_rfl h1 (U i₀ j)).1)
      _ v₁ (hU s hs hs' i₀).1 (hU 1 le_rfl h1 i₀).1
  have hsel (i : I) : Selects Ω hΩb p hp hpn b (U i) v₁.value :=
    selects_of_strong_jets hΩb hp hpn hb (G := G) fun s hs hss =>
      @strong_value_and_gradient n Ω s p ⟨hs⟩ ‹Fact (1 ≤ p)› _ _ _ _ G
        (fun j => (hA s hs hss (U i j)).1) (fun j => (hA s hs hss (U i j)).2)
        (hjet s hs hss).1 ((hjet s hs hss).2.fun_comp WithLp.ofLp) (hU s hs hss i).1
  have hnorm : IsLoadNormalized P Ω hΩb hΩL p g (⇑v₁.value) := by
    have h := normalize_auxiliary_limit hΩb hΩL P g (ws 1 le_rfl h1) v₁ (hlim 1 le_rfl h1)
      w (hws 1 le_rfl h1)
    cases P <;> exact h hn
  refine ⟨v₁.value, ?_, hsel, hnorm⟩
  intro s hs hs'
  exact ⟨A s hs hs', ws s hs hs', v s hs hs', hA s hs hs', hws s hs hs', (hjet s hs hs').1,
    hlim s hs hs', fun i => (hU s hs hs' i).2⟩

private theorem assemble_common_limits {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] [Fact (1 ≤ (1 : ℝ))] (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (hb : IsCenteredField Ω p hp hpn b)
    (lam : SignedMeasure ↥(P.carrier Ω)) (g : PrescribedTrace P Ω hΩb hΩL p)
    (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (D : PureAuxiliaries P Ω hΩb hΩL p hp hpn b lam g L)
    (c : ℝ) (hc : 0 < c) (hcomp : HasAuxiliaryComparison P Ω hΩb hΩL p b c)
    (hbase : ∃ μs U, IsLoadApproximation P Ω hΩb hΩL p b lam g L μs (fun _ => L) U) :
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    let C (s : ℝ) := (2 * (μ Set.univ ^ (1 / s - 1 / p)).toReal + 1) * c ^ (p - 1)⁻¹
    let IsApprox := IsLoadApproximation P Ω hΩb hΩL p b lam g L
    let Normalized := IsLoadNormalized P Ω hΩb hΩL p g
    ∃ u : (Fin n → ℝ) → ℝ,
    (∀ μs Ls U, IsApprox μs Ls U → ∀ l,
      Tendsto (fun j => ‖Ls j - (D.pairings l + sliceCorrection P Ω hΩb p L (Ls j) •
          D.initialPairing)‖)
        atTop (𝓝 ‖L - D.pairings l‖)) ∧
    (∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
      letI : Fact (1 ≤ s) := ⟨hs⟩
      ∃ (A : SobolevSpace Ω p →ₗ[ℝ] SobolevSpace Ω s)
        (ws : ℕ → SobolevSpace Ω s) (v : SobolevSpace Ω s),
        (∀ Z, (A Z).value =ᵐ[μ] Z.value ∧ (A Z).grad =ᵐ[μ] Z.grad) ∧
        (∀ l, (ws l).value =ᵐ[μ] D.limits l) ∧ v.value =ᵐ[μ] u ∧ Tendsto ws atTop (𝓝 v) ∧
        ∀ μs Ls U, IsApprox μs Ls U → ∀ l,
          atTop.limsup (fun j => ‖A (U j) - ws l‖ₑ) ≤
            ENNReal.ofReal (C s * ‖L - D.pairings l‖ ^ (p - 1)⁻¹)) ∧
    (∀ μs Ls U, IsApprox μs Ls U → Selects Ω hΩb p hp hpn b U u) ∧ Normalized u := by
  intro μ C IsApprox Normalized
  have hcompare := compare_auxiliary_runs P Ω hΩb hΩL p hp hpn b lam g L D c (hcomp)
  let I := {x : (ℕ → SignedMeasure ↥(P.carrier Ω)) × (ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) ×
      (ℕ → SobolevSpace Ω p) // IsLoadApproximation P Ω hΩb hΩL p b lam g L x.1 x.2.1 x.2.2}
  let U (i : I) := i.val.2.2
  have hI : Nonempty I := by
    obtain ⟨μs, U, ha⟩ := hbase
    exact ⟨⟨(μs, fun _ => L, U), ha⟩⟩
  obtain ⟨i₀⟩ := hI
  let e (l : ℕ) := ‖L - D.pairings l‖
  let e' (i : I) (l j : ℕ) :=
    ‖i.val.2.1 j - (D.pairings l + sliceCorrection P Ω hΩb p L (i.val.2.1 j) • D.initialPairing)‖
  let nV : NormedSpace ℝ ↥(P.testSubmodule Ω p) :=
    Submodule.normedSpace (𝕜 := ℝ) (P.testSubmodule Ω p)
  have he (l : ℕ) : 0 ≤ e l :=
    @ContinuousLinearMap.opNorm_nonneg ℝ ℝ ↥(P.testSubmodule Ω p) ℝ _ _ _ _ nV _ _ (L -
        D.pairings l)
  have hswap (l : ℕ) : e l = ‖D.pairings l - L‖ :=
    @dual_norm_sub_comm ↥(P.testSubmodule Ω p) _ nV L (D.pairings l)
  have helim : Tendsto e atTop (𝓝 0) := D.pairingLimit.congr (fun l => (hswap l).symm)
  have haux (i : I) (l : ℕ) := hcompare i.val.1 i.val.2.1 (U i) i.property l
  have hex := @common_auxiliary_limit n Ω hΩb hΩL p ‹Fact (1 ≤ p)› hp hpn P b
    hb g I i₀ U D.limits e e' c hc he helim (fun i l => (haux i l).1)
      (fun i l => (haux i l).2) D.normalized
  let u := Classical.choose hex
  have hspec := Classical.choose_spec hex
  refine ⟨u, ?_, ?_, ?_, hspec.2.2⟩
  · exact fun μs Ls U ha l => (hcompare μs Ls U ha l).1
  · intro s hs hs'
    obtain ⟨A, ws, v, hA, hws, hv, hl, hle⟩ := hspec.1 s hs hs'
    refine ⟨A, ws, v, hA, hws, hv, hl, ?_⟩
    intro μs Ls U ha l
    let i : I := ⟨(μs, Ls, U), ha⟩
    exact hle i l
  · intro μs Ls U ha
    let i : I := ⟨(μs, Ls, U), ha⟩
    exact hspec.2.1 i

private theorem assembled_load_selection {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (ν : ℝ) (hν : 0 < ν) :
    letI : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    ∃ C : ℝ → ℝ, (∀ s : ℝ, 1 ≤ s → s < sStar n p hp hpn → 0 < C s) ∧
      ∀ (P : Problem) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)),
        IsCenteredFieldWithRecessionRate Ω p hp hpn b →
        ∀ Λ : ℝ, SatisfiesCenteredStructure Ω p hp hpn ν Λ b →
        ∀ (lam : SignedMeasure ↥(P.carrier Ω)) (g : PrescribedTrace P Ω hΩb hΩL p)
          (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ),
          let IsApprox := IsLoadApproximation P Ω hΩb hΩL p b lam g L
          let Normalized := IsLoadNormalized P Ω hΩb hΩL p g
          IsLoadBalanced P Ω hΩb p lam L →
          ∃ (γ₀ : SignedMeasure ↥(P.carrier Ω)) (γ : ℕ → SignedMeasure ↥(P.carrier Ω))
            (F₀ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (F : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
            (w : ℕ → ((Fin n → ℝ) → ℝ)) (u : (Fin n → ℝ) → ℝ),
            IsEnergyPairing P Ω hΩb hΩL p γ₀ F₀ ∧
            (∀ l, IsEnergyPairing P Ω hΩb hΩL p (γ l) (F l)) ∧
            (∀ μs Ls U, IsApprox μs Ls U → ∀ l,
              Tendsto (fun j => ‖Ls j - (F l + sliceCorrection P Ω hΩb p L (Ls j) • F₀)‖)
                atTop (𝓝 ‖L - F l‖)) ∧
            (∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
              letI : Fact (1 ≤ s) := ⟨hs⟩
              ∃ (A : SobolevSpace Ω p →ₗ[ℝ] SobolevSpace Ω s)
                (ws : ℕ → SobolevSpace Ω s) (v : SobolevSpace Ω s),
                (∀ Z, (A Z).value =ᵐ[μ] Z.value ∧ (A Z).grad =ᵐ[μ] Z.grad) ∧
                (∀ l, (ws l).value =ᵐ[μ] w l) ∧ v.value =ᵐ[μ] u ∧ Tendsto ws atTop (𝓝 v) ∧
                ∀ μs Ls U, IsApprox μs Ls U → ∀ l,
                  atTop.limsup (fun j => ‖A (U j) - ws l‖ₑ) ≤
                    ENNReal.ofReal (C s * ‖L - F l‖ ^ (p - 1)⁻¹)) ∧
            (∀ μs Ls U, IsApprox μs Ls U → Selects Ω hΩb p hp hpn b U u) ∧ Normalized u := by
  intro μ
  let : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
  have hn : n ≠ 0 := by
    intro hn
    simp only [hn, Nat.cast_zero] at hpn
    linarith
  let : NeZero n := ⟨hn⟩
  obtain ⟨c, hc, hcomp⟩ := uniform_auxiliary_comparison Ω hΩb hΩc hΩL p hp hpn ν hν
  let C (s : ℝ) := (2 * (μ Set.univ ^ (1 / s - 1 / p)).toReal + 1) * c ^ (p - 1)⁻¹
  refine ⟨C, fun _ _ _ => by dsimp [C]; positivity, ?_⟩
  intro P b hb Λ hbstruct lam g L IsApprox Normalized hbal
  let D := Classical.choice
    (@choose_pure_auxiliaries n ‹NeZero n› Ω hΩb hΩc hΩL p ‹Fact (1 ≤ p)› hp hpn P b hb lam g L
        hbal)
  have hbase := fixed_strict_approximation Ω hΩb hΩc hΩL p hp hpn P b hb lam g L hbal
  have hex := assemble_common_limits P Ω hΩb hΩL p hp hpn b ⟨ν, Λ, hbstruct⟩ lam g L D c hc
    (hcomp P b Λ hbstruct) hbase
  exact ⟨D.initial, D.slices, D.initialPairing, D.pairings, D.limits, Classical.choose hex,
      D.initialEnergy,
    D.sliceEnergy, Classical.choose_spec hex⟩

/-- `prop:loads#step3`. The dual-norm comparison with the auxiliary pure
solutions gives the fixed-`l` limsup estimate and the common subcritical limit. Every strict
approximation selects this limit, with the prescribed trace or zero mean. -/
theorem prop_loads.step3 {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (ν : ℝ) (hν : 0 < ν) :
    letI : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    let IsBalanced (P : Problem) (lam : SignedMeasure ↥(P.carrier Ω))
        (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) : Prop :=
      match P, lam, L with
      | .dirichlet, _, _ => True
      | .neumann, lam, L => IsNeumannBalanced Ω hΩb p lam L
    let IsApprox (P : Problem) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
        (lam : SignedMeasure ↥(P.carrier Ω)) (g : PrescribedTrace P Ω hΩb hΩL p)
        (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
        (μs : ℕ → SignedMeasure ↥(P.carrier Ω))
        (Ls : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (U : ℕ → SobolevSpace Ω p) : Prop :=
      match P, lam, g, L, μs, Ls with
      | .dirichlet, lam, g, L, μs, Ls => ∃ gs : ℕ → TraceSpace Ω hΩb hΩL p,
          IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p b lam L g μs Ls gs U
      | .neumann, lam, _, L, μs, Ls =>
          IsStrictEnergyApproximationNeumann Ω hΩb hΩL p b lam L μs Ls U
    let Normalized (P : Problem) (g : PrescribedTrace P Ω hΩb hΩL p) (u : (Fin n → ℝ) → ℝ) : Prop :=
      match P, g with
      | .dirichlet, g => ∀ G : SobolevSpace Ω p, Submodule.Quotient.mk G = g →
          ∃ z : ↥(zeroTraceSubspace Ω 1), (z : SobolevSpace Ω 1).value =ᵐ[μ]
            fun x => u x - G.value x
      | .neumann, _ => ∫ x in (Ω : Set (Fin n → ℝ)), u x = 0
    let correction (P : Problem) (L F : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) : ℝ :=
      match P, L, F with
      | .dirichlet, _, _ => 0
      | .neumann, L, F => (F - L) ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩
    ∃ C : ℝ → ℝ, (∀ s : ℝ, 1 ≤ s → s < sStar n p hp hpn → 0 < C s) ∧
      ∀ (P : Problem) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)),
        IsCenteredFieldWithRecessionRate Ω p hp hpn b →
        ∀ Λ : ℝ, SatisfiesCenteredStructure Ω p hp hpn ν Λ b →
        ∀ (lam : SignedMeasure ↥(P.carrier Ω)) (g : PrescribedTrace P Ω hΩb hΩL p)
          (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ),
          IsBalanced P lam L →
          ∃ (γ₀ : SignedMeasure ↥(P.carrier Ω)) (γ : ℕ → SignedMeasure ↥(P.carrier Ω))
            (F₀ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (F : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
            (w : ℕ → ((Fin n → ℝ) → ℝ)) (u : (Fin n → ℝ) → ℝ),
            IsEnergyPairing P Ω hΩb hΩL p γ₀ F₀ ∧
            (∀ l, IsEnergyPairing P Ω hΩb hΩL p (γ l) (F l)) ∧
            (∀ μs Ls U, IsApprox P b lam g L μs Ls U → ∀ l,
              Tendsto (fun j => ‖Ls j - (F l + correction P L (Ls j) • F₀)‖) atTop (𝓝 ‖L - F l‖)) ∧
            (∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
              letI : Fact (1 ≤ s) := ⟨hs⟩
              ∃ (A : SobolevSpace Ω p →ₗ[ℝ] SobolevSpace Ω s)
                (ws : ℕ → SobolevSpace Ω s) (v : SobolevSpace Ω s),
                (∀ Z, (A Z).value =ᵐ[μ] Z.value ∧ (A Z).grad =ᵐ[μ] Z.grad) ∧
                (∀ l, (ws l).value =ᵐ[μ] w l) ∧ v.value =ᵐ[μ] u ∧ Tendsto ws atTop (𝓝 v) ∧
                ∀ μs Ls U, IsApprox P b lam g L μs Ls U → ∀ l,
                  atTop.limsup (fun j => ‖A (U j) - ws l‖ₑ) ≤
                    ENNReal.ofReal (C s * ‖L - F l‖ ^ (p - 1)⁻¹)) ∧
            (∀ μs Ls U, IsApprox P b lam g L μs Ls U → Selects Ω hΩb p hp hpn b U u) ∧
                Normalized P g u :=
  assembled_load_selection Ω hΩb hΩc hΩL p hp hpn ν hν

end PLaplace.Paper

end
