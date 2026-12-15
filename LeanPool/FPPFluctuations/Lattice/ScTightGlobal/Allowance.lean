/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.Linarith

/-! Construction of an integrable allowance from the free kernel shortfall tail. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory Filter Set
open scoped ENNReal Topology

/-- The nonnegative part of the worst shortfall, with infinity allowed. -/
@[expose] noncomputable def ScStripFrame.freeKernelShortfall
    (c : ScStripFrame) (μ : PtNorm 1) (o : Vertex 1) (N : ℕ) (a : ℤ → ℤ → ℝ)
    (ω : Config 1) : ℝ≥0∞ :=
  ⨆ i : ℤ, ⨆ j : ℤ, ENNReal.ofReal (a i j - c.freeKernel μ o N ω i j)

theorem ScStripFrame.measurable_freeKernelShortfall (c : ScStripFrame)
    (μ : PtNorm 1) (o : Vertex 1) (N : ℕ) (a : ℤ → ℤ → ℝ) :
    Measurable (c.freeKernelShortfall μ o N a) := by
  refine Measurable.iSup fun i => Measurable.iSup fun j => Measurable.ennreal_ofReal ?_
  unfold ScStripFrame.freeKernel ScStripFrame.reduced
  exact measurable_const.sub (((measurable_passageTime_real _ _).sub measurable_const).div_const _)

theorem ScStripFrame.freeKernelShortfall_ae_lt_top_integrable
    (c : ScStripFrame) (μ : PtNorm 1) (o : Vertex 1) (N : ℕ) (a : ℤ → ℤ → ℝ)
    (P : Measure (Config 1)) {C b : ℝ} (hC : 0 ≤ C) (hb : 0 < b)
    (htail : ∀ l : ℝ, 0 ≤ l →
      P {ω | ∃ i j : ℤ, c.freeKernel μ o N ω i j < a i j - l} ≤
        ENNReal.ofReal (C * Real.exp (-(b * (1 + l) ^ (1 / 4 : ℝ))))) :
    (∀ᵐ ω ∂P, c.freeKernelShortfall μ o N a ω < ⊤) ∧
    Integrable (fun ω => (c.freeKernelShortfall μ o N a ω).toReal) P ∧
    ∀ᵐ ω ∂P, ∀ i j : ℤ, a i j - (c.freeKernelShortfall μ o N a ω).toReal ≤
      c.freeKernel μ o N ω i j := by
  let Z := c.freeKernelShortfall μ o N a
  have hm := c.measurable_freeKernelShortfall μ o N a
  have hlevel (l : ℝ) (hl : 0 ≤ l) :
      {ω | ENNReal.ofReal l < Z ω} = {ω | ∃ i j : ℤ, c.freeKernel μ o N ω i j < a i j - l} := by
    ext ω
    simp only [Z, ScStripFrame.freeKernelShortfall, mem_ofPred_eq, lt_iSup_iff,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg hl, lt_sub_comm]
  have htail' (l : ℝ) (hl : 0 ≤ l) :
      P {ω | ENNReal.ofReal l < Z ω} ≤ ENNReal.ofReal (C * Real.exp (-(b * l ^ (1 / 4 : ℝ)))) := by
    rw [hlevel l hl]
    refine (htail l hl).trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_left _ hC
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hl (by linarith) (by norm_num)) hb.le))
  have hfin : ∀ᵐ ω ∂P, Z ω < ⊤ := by
    have hlim : Tendsto (fun l : ℝ => ENNReal.ofReal (C * Real.exp (-(b * l ^ (1 / 4 : ℝ)))))
        atTop (𝓝 0) := by
      have hpow := (tendsto_rpow_atTop (show 0 < (1 / 4 : ℝ) by norm_num)).const_mul_atTop hb
      have hex := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hpow)).const_mul C
      simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto (C * 0)).comp hex
    have hn : P {ω | Z ω = ⊤} ≤ 0 := by
      apply ge_of_tendsto hlim
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with l hl
      refine (measure_mono ?_).trans (htail' l hl)
      intro ω hω
      change Z ω = ⊤ at hω
      change ENNReal.ofReal l < Z ω
      rw [hω]
      exact ENNReal.ofReal_lt_top
    rw [ae_iff]
    simpa only [not_lt_top_iff, nonpos_iff_eq_zero] using hn
  refine ⟨hfin, ?_, ?_⟩
  · have hm' := hm.ennreal_toReal
    have hnonneg : 0 ≤ᵐ[P] fun ω => (Z ω).toReal := ae_of_all _ fun _ => ENNReal.toReal_nonneg
    refine ⟨hm'.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnonneg).2 ?_⟩
    rw [lintegral_eq_lintegral_meas_lt P hnonneg hm'.aemeasurable]
    have hmajor : IntegrableOn (fun l : ℝ => C * Real.exp (-(b * l ^ (1 / 4 : ℝ)))) (Ioi 0) := by
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0)
        (by norm_num) (show 0 < (1 / 4 : ℝ) by norm_num) hb
      simpa only [IntegrableOn, Real.rpow_zero, one_mul, neg_mul] using h.const_mul C
    have hsub (l : ℝ) (hl : 0 ≤ l) :
        {ω | l < (Z ω).toReal} ⊆ {ω | ENNReal.ofReal l < Z ω} := by
      intro ω hω
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hl).2 hω).trans_le ENNReal.ofReal_toReal_le
    have hmajor' := (hasFiniteIntegral_iff_ofReal (ae_of_all (volume.restrict (Ioi 0))
      fun l => mul_nonneg hC (Real.exp_pos (-(b * l ^ (1 / 4 : ℝ)))).le)).1 hmajor.hasFiniteIntegral
    exact (setLIntegral_mono' measurableSet_Ioi (fun l hl =>
      (measure_mono (hsub l (le_of_lt (mem_Ioi.mp hl)))).trans
        (htail' l (le_of_lt (mem_Ioi.mp hl))))).trans_lt hmajor'
  · filter_upwards [hfin] with ω hω i j
    have hle : ENNReal.ofReal (a i j - c.freeKernel μ o N ω i j) ≤ Z ω :=
      (le_iSup (fun j => ENNReal.ofReal (a i j - c.freeKernel μ o N ω i j)) j).trans
        (le_iSup (fun i => ⨆ j, ENNReal.ofReal (a i j - c.freeKernel μ o N ω i j)) i)
    have hle' := ENNReal.toReal_mono hω.ne hle
    rw [ENNReal.toReal_ofReal'] at hle'
    exact sub_le_comm.mp ((le_max_left _ _).trans hle')

end FPPLattice
