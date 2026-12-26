/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntEpiProps
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Data.Rat.Encodable

/-! Fixed-fiber measurability and integrability of limiting intrinsic costs. -/

public section

namespace FPPLattice

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- Fixed endpoints give a measurable extended cost on the entire hyperspace. -/
theorem intPoint_measurable_epiCost (x y : ℝ) :
    Measurable (fun E : intEpiSpace => intEpiCost E x y) := by
  apply measurable_of_Iio
  intro c
  let I := {p : ℚ × ℚ // ((p.2 : ℝ) : EReal) < c}
  let U (p : I) : Set (ℝ × ℝ × ℝ) :=
    {x} ×ˢ ({y} ×ˢ Icc (p.val.1 : ℝ) (p.val.2 : ℝ))
  have hU (p : I) : IsCompact (U p) :=
    isCompact_singleton.prod (isCompact_singleton.prod isCompact_Icc)
  have heq : (fun E : intEpiSpace => intEpiCost E x y) ⁻¹' Iio c =
      ⋃ p : I, (intMiss (U p))ᶜ := by
    ext E
    constructor
    · intro h
      change sInf ((fun z : ℝ => (z : EReal)) '' {z | intEpiReach E x y z}) < c at h
      obtain ⟨_, ⟨z, hz, rfl⟩, hzc⟩ := sInf_lt_iff.mp h
      obtain ⟨a, ha⟩ := exists_rat_lt z
      obtain ⟨b, hb, hbc⟩ := EReal.exists_rat_btwn_of_lt hzc
      have hb' : z ≤ (b : ℝ) := (EReal.coe_lt_coe_iff.mp hb).le
      refine mem_iUnion.mpr ⟨⟨(a, b), hbc⟩, ?_⟩
      exact fun hmiss => hmiss (x, y, z) ⟨rfl, rfl, ha.le, hb'⟩ hz
    · intro h
      obtain ⟨p, hp⟩ := mem_iUnion.mp h
      have hm : ¬ ∀ z ∈ U p, ¬ intEpiReach E z.1 z.2.1 z.2.2 := hp
      push Not at hm
      obtain ⟨⟨a, b, z⟩, hmem, hz⟩ := hm
      rcases hmem with ⟨ha, hb, _, hzle⟩
      change a = x at ha
      change b = y at hb
      subst a
      subst b
      have hle : intEpiCost E x y ≤ (z : EReal) := sInf_le ⟨z, hz, rfl⟩
      exact hle.trans_lt ((EReal.coe_le_coe_iff.mpr hzle).trans_lt p.property)
  rw [heq]
  exact MeasurableSet.iUnion fun p => (int_isOpen_miss (hU p)).isClosed_compl.measurableSet

private theorem intPoint_integrable_nonneg_of_tail {Ω : Type*} [MeasurableSpace Ω]
    (M : Measure Ω) [IsProbabilityMeasure M] {f : Ω → ℝ} (hf : Measurable f)
    (hf₀ : ∀ ω, 0 ≤ f ω) {A : ℝ} (hA : 0 < A)
    (htail : ∀ u : ℝ, 1 ≤ u →
      M {ω | 1 + A * u ^ 2 < f ω} ≤ ENNReal.ofReal (Real.exp (-u))) :
    Integrable f M := by
  let D := 1 + A
  have hD : 0 < D := by dsimp [D]; positivity
  let b := D⁻¹ ^ (1 / 2 : ℝ)
  have hb : 0 < b := Real.rpow_pos_of_pos (inv_pos.mpr hD) _
  let g : ℝ → ℝ := fun s => Real.exp 1 * Real.exp (-(b * s ^ (1 / 2 : ℝ)))
  have hg : IntegrableOn g (Ioi 0) := by
    apply Integrable.const_mul
    have H := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0)
      (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) hb
    simpa only [IntegrableOn, Real.rpow_zero, one_mul, neg_mul] using H
  have hgs (s : ℝ) (hs : 0 ≤ s) : b * s ^ (1 / 2 : ℝ) = Real.sqrt (s / D) := by
    rw [Real.sqrt_eq_rpow]
    rw [show s / D = D⁻¹ * s by rw [div_eq_mul_inv, mul_comm],
      Real.mul_rpow (inv_nonneg.mpr hD.le) hs]
  have hdom : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      M {ω | s < f ω} ≤ ENNReal.ofReal (g s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs₀ : 0 ≤ s := (mem_Ioi.mp hs).le
    have hg' : g s = Real.exp (1 - Real.sqrt (s / D)) := by
      dsimp only [g]
      rw [hgs s hs₀, sub_eq_add_neg, Real.exp_add]
    rw [hg']
    by_cases h : s < D
    · have hsmall : Real.sqrt (s / D) ≤ 1 := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ((div_le_one hD).mpr h.le)
      calc
        _ ≤ 1 := prob_le_one
        _ ≤ _ := by
          rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le]
          exact Real.one_le_exp_iff.mpr (sub_nonneg.mpr hsmall)
    · let u := Real.sqrt (s / D)
      have hu : 1 ≤ u := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ((one_le_div hD).mpr (le_of_not_gt h))
      have hu2 : u ^ 2 = s / D := Real.sq_sqrt (div_nonneg hs₀ hD.le)
      have hcut : 1 + A * u ^ 2 ≤ s := by
        rw [hu2]
        have hratio : 1 ≤ s / D := (one_le_div hD).mpr (le_of_not_gt h)
        have hmul := mul_div_cancel₀ s hD.ne'
        change D * (s / D) = s at hmul
        dsimp only [D] at hmul
        linarith only [hmul, hratio]
      calc
        _ ≤ M {ω | 1 + A * u ^ 2 < f ω} := measure_mono fun ω hω => hcut.trans_lt hω
        _ ≤ ENNReal.ofReal (Real.exp (-u)) := htail u hu
        _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by change -u ≤ 1 - u; linarith))
  refine ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf₀)).mpr ?_⟩
  rw [lintegral_eq_lintegral_meas_lt M (Eventually.of_forall hf₀) hf.aemeasurable]
  have hg₀ : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] g :=
    Eventually.of_forall fun s => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  exact (lintegral_mono_ae hdom).trans_lt ((hasFiniteIntegral_iff_ofReal hg₀).mp hg.2)

/-- A finite lower support and quadratic-in-parameter upper tails give a finite real cost. -/
theorem intPoint_epiCost_integrable_of_tail (M : Measure intEpiSpace) [IsProbabilityMeasure M]
    (x y b : ℝ) (hlo : ∀ᵐ E ∂M, ∀ z, intEpiReach E x y z → b ≤ z)
    (A : ℝ) (hA : 0 < A)
    (hhi : ∀ u : ℝ, 1 ≤ u →
      1 - ENNReal.ofReal (Real.exp (-u)) ≤ M {E | intEpiReach E x y (1 + A * u ^ 2)}) :
    (∀ᵐ E ∂M, ∃ z : ℝ, intEpiCost E x y = (z : EReal)) ∧
      Integrable (fun E => (intEpiCost E x y).toReal) M := by
  let X := fun E : intEpiSpace => intEpiCost E x y
  have hX : Measurable X := intPoint_measurable_epiCost x y
  have hlow : ∀ᵐ E ∂M, (b : EReal) ≤ X E := by
    filter_upwards [hlo] with E hE
    exact le_sInf (by rintro _ ⟨z, hz, rfl⟩; exact EReal.coe_le_coe_iff.mpr (hE z hz))
  have hcomp (u : ℝ) (hu : 1 ≤ u) :
      M {E | ¬intEpiReach E x y (1 + A * u ^ 2)} ≤ ENNReal.ofReal (Real.exp (-u)) := by
    let B := {E | intEpiReach E x y (1 + A * u ^ 2)}
    have hB : MeasurableSet B :=
      (int_isClosed_epiIncidence.preimage (continuous_id.prodMk continuous_const)).measurableSet
    change M Bᶜ ≤ _
    rw [measure_compl hB (measure_ne_top M B), measure_univ]
    calc
      _ ≤ 1 - (1 - ENNReal.ofReal (Real.exp (-u))) := tsub_le_tsub_left (hhi u hu) _
      _ ≤ _ := tsub_tsub_le
  have htop : ∀ᵐ E ∂M, X E ≠ ⊤ := by
    rw [ae_iff]
    apply le_antisymm _ bot_le
    have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      Real.tendsto_exp_neg_atTop_nhds_zero
    rw [ENNReal.ofReal_zero] at hlim
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    refine (measure_mono ?_).trans (hcomp u hu)
    intro E hE hreach
    have hEq : X E = ⊤ := by
      by_contra hn
      exact hE hn
    exact ((int_epiCost_eq_top_iff E x y).mp hEq) ⟨_, hreach⟩
  have hfinite : ∀ᵐ E ∂M, ∃ z : ℝ, X E = (z : EReal) := by
    filter_upwards [hlow, htop] with E hE htop'
    have hbot : X E ≠ ⊥ := ((EReal.bot_lt_coe b).trans_le hE).ne'
    exact ⟨(X E).toReal, (EReal.coe_toReal htop' hbot).symm⟩
  refine ⟨hfinite, ?_⟩
  let f := fun E : intEpiSpace => (X E).toReal
  let fpos := fun E : intEpiSpace => max (f E) 0
  have hf : Measurable f := measurable_ereal_toReal.comp hX
  have hpos : Integrable fpos M := by
    refine intPoint_integrable_nonneg_of_tail M (hf.max measurable_const)
      (fun E => le_max_right _ _) hA ?_
    intro u hu
    refine le_trans (measure_mono_ae ?_) (hcomp u hu)
    filter_upwards [hfinite] with E hE hlt hr
    obtain ⟨z, hz⟩ := hE
    have hz' : f E = z := by rw [show f E = (X E).toReal from rfl, hz, EReal.toReal_coe]
    have hle : X E ≤ ((1 + A * u ^ 2 : ℝ) : EReal) := sInf_le ⟨_, hr, rfl⟩
    rw [hz, EReal.coe_le_coe_iff] at hle
    exact hlt.not_ge (max_le (hz'.trans_le hle) (by positivity))
  apply (hpos.add (integrable_const |b|)).mono' hf.aestronglyMeasurable
  filter_upwards [hfinite, hlow] with E hE hlow'
  obtain ⟨z, hz⟩ := hE
  have hz' : f E = z := by rw [show f E = (X E).toReal from rfl, hz, EReal.toReal_coe]
  rw [hz, EReal.coe_le_coe_iff] at hlow'
  rw [Real.norm_eq_abs]
  change |f E| ≤ max (f E) 0 + |b|
  have hnonneg : 0 ≤ max (f E) 0 := le_max_right _ _
  refine abs_le.mpr ⟨?_, le_add_of_le_of_nonneg (le_max_left _ _) (abs_nonneg _)⟩
  linarith only [hz', hlow', neg_abs_le b, hnonneg]

end FPPLattice
