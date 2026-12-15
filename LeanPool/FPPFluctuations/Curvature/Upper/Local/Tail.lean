/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Upper.Local.Defs
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import LeanPool.FPPFluctuations.Lattice.ScTightGlobal.Sum
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-! Measurability, integer-mesh union bounds, and the moment estimate from the tail. -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice MeasureTheory Filter Set
open scoped ENNReal Topology

theorem measurable_upperLocalShortfall (μ : PtNorm 1) (σ : ℤ)
    (n t Q w p c ε H : ℝ) (o : Vertex 1) :
    Measurable (upperLocalShortfall μ σ n t Q w p c ε H o) := by
  refine Measurable.iSup fun q₁ => Measurable.iSup fun q₂ => Measurable.iSup fun _ =>
    Measurable.ennreal_ofReal ?_
  exact measurable_const.sub (((measurable_passageTime_real _ _).sub measurable_const).div_const _)

theorem upper_local_shortfall_level (μ : PtNorm 1) (σ : ℤ)
    (n t Q w p c ε H l : ℝ) (o : Vertex 1) (hl : 0 ≤ l) :
    {ω | ENNReal.ofReal l < upperLocalShortfall μ σ n t Q w p c ε H o ω} =
      {ω | ∃ q₁ q₂ : Vertex 1, (-H ≤ upperAdaptedR σ n t (q₁ - o) ∧
        upperAdaptedR σ n t (q₁ - o) ≤ upperAdaptedR σ n t (q₂ - o) ∧
        upperAdaptedR σ n t (q₂ - o) ≤ H) ∧
        ((passageTime ω q₁ q₂ : ℝ) - upperForm μ t p (point (q₂ - q₁))) / Q <
          c * |upperAdaptedY σ n t w (q₂ - o) - upperAdaptedY σ n t w (q₁ - o)| -
          ε * (|upperAdaptedY σ n t w (q₁ - o)| + |upperAdaptedY σ n t w (q₂ - o)|) - l} := by
  ext ω
  simp only [mem_ofPred_eq, upperLocalShortfall, lt_iSup_iff,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg hl, lt_sub_comm, exists_prop]

theorem upper_local_sum_mesh {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {K b : ℝ} (hK : 0 < K) (hb : 0 < b) :
    ∃ B : ℝ, 0 < B ∧ ∀ l : ℝ, 0 ≤ l → ∀ E : ℤ → ℤ → ℤ → ℤ → Set Ω,
      (∀ i j k m, P (E i j k m) ≤ ENNReal.ofReal (K * Real.exp
        (-(b * (1 + l + |(i : ℝ)| + |(j : ℝ)| + |(k : ℝ)| + |(m : ℝ)|) ^ (1 / 4 : ℝ))))) →
      P (⋃ i, ⋃ j, ⋃ k, ⋃ m, E i j k m) ≤
        ENNReal.ofReal (B * Real.exp (-(b / 3 / 3 * (1 + l) ^ (1 / 4 : ℝ)))) := by
  obtain ⟨A, hA, hs⟩ := sc_tight_exists_sum_bound P hK hb
  obtain ⟨B, hB, hs'⟩ := sc_tight_exists_sum_bound P hA (show 0 < b / 3 by positivity)
  refine ⟨B, hB, fun l hl E hE => hs' l hl _ fun i j => ?_⟩
  have heq : 1 + (l + |(i : ℝ)| + |(j : ℝ)|) = 1 + l + |(i : ℝ)| + |(j : ℝ)| := by ring
  simpa only [heq] using hs (l + |(i : ℝ)| + |(j : ℝ)|) (by positivity) (E i j)
    (fun k m => by simpa only [heq] using hE i j k m)

theorem upper_local_moment_of_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
  [IsProbabilityMeasure P]
    {B b : ℝ} (hB : 0 ≤ B) (hb : 0 < b) (k : ℕ) :
    ∃ C : ℝ, ∀ U : Ω → ℝ≥0∞, Measurable U →
      (∀ l : ℝ, 0 ≤ l → P {ω | ENNReal.ofReal l < U ω} ≤
        ENNReal.ofReal (B * Real.exp (-(b * (1 + l) ^ (1 / 4 : ℝ))))) →
      ∫⁻ ω, U ω ^ k ∂P ≤ ENNReal.ofReal C := by
  cases k with
  | zero =>
    exact ⟨1, fun U _ _ => by simp⟩
  | succ k =>
    let g (l : ℝ) := (k + 1 : ℝ) * l ^ k
    let M (l : ℝ) := B * Real.exp (-(b * l ^ (1 / 4 : ℝ))) * g l
    have hg : Continuous g := continuous_const.mul (continuous_id.pow _)
    have hmajor : IntegrableOn M (Ioi 0) := by
      have hh := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (k : ℝ))
        (by linarith only [Nat.cast_nonneg (α := ℝ) k] : -1 < (k : ℝ)) (show 0 < (1 / 4 : ℝ) by
          norm_num) hb
      have hEq : M = fun l : ℝ => (B * (k + 1 : ℝ)) *
          (l ^ (k : ℝ) * Real.exp (-b * l ^ (1 / 4 : ℝ))) := by
        funext l
        rw [Real.rpow_natCast]
        dsimp [M, g]
        ring_nf
      rw [hEq]
      exact hh.const_mul _
    let V := ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (M l)
    have hV : V < ⊤ :=
      (hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioi).2
        (ae_of_all _ fun l hl => by
          have := mem_Ioi.mp hl
          dsimp [M, g]
          positivity))).1 hmajor.hasFiniteIntegral
    refine ⟨V.toReal, fun U hm ht => ?_⟩
    rw [ENNReal.ofReal_toReal hV.ne]
    have hfin : ∀ᵐ ω ∂P, U ω < ⊤ := by
      have hlim : Tendsto (fun l : ℝ => ENNReal.ofReal
          (B * Real.exp (-(b * (1 + l) ^ (1 / 4 : ℝ))))) atTop (𝓝 0) := by
        have hp := ((tendsto_rpow_atTop (show 0 < (1 / 4 : ℝ) by norm_num)).comp
          (tendsto_atTop_add_const_left _ (1 : ℝ) tendsto_id)).const_mul_atTop hb
        have he := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hp)).const_mul B
        simpa only [Function.comp_def, id_eq, mul_zero, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto (B * 0)).comp he
      have h := show P {ω | U ω = ⊤} ≤ 0 by
        apply ge_of_tendsto hlim
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with l hl
        apply (measure_mono ?_).trans (ht l hl)
        intro ω hω
        change U ω = ⊤ at hω
        change ENNReal.ofReal l < U ω
        rw [hω]
        exact ENNReal.ofReal_lt_top
      rw [ae_iff]
      simpa only [not_lt_top_iff, nonpos_iff_eq_zero] using h
    have hpow (z : ℝ) : (∫ l in 0..z, g l) = z ^ (k + 1) := by
      simp only [g, intervalIntegral.integral_const_mul, integral_pow, sub_zero,
        zero_pow (Nat.succ_ne_zero _)]
      field_simp
    calc
      _ = ∫⁻ ω, ENNReal.ofReal (∫ l in 0..(U ω).toReal, g l) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hfin] with ω hω
        rw [hpow, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω.ne]
      _ = ∫⁻ l in Ioi 0, P {ω | l < (U ω).toReal} * ENNReal.ofReal (g l) :=
        lintegral_comp_eq_lintegral_meas_lt_mul P (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
          hm.ennreal_toReal.aemeasurable (fun t _ => hg.intervalIntegrable _ _)
          ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun l hl => by
            have := mem_Ioi.mp hl
            dsimp [g]
            positivity))
      _ ≤ V := by
        apply setLIntegral_mono' measurableSet_Ioi
        intro l hl
        have hl₀ := (mem_Ioi.mp hl).le
        have hsub : {ω | l < (U ω).toReal} ⊆ {ω | ENNReal.ofReal l < U ω} :=
          fun _ h => ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hl₀).2 h).trans_le
            ENNReal.ofReal_toReal_le
        rw [show M l = (B * Real.exp (-(b * l ^ (1 / 4 : ℝ)))) * g l from rfl,
          ENNReal.ofReal_mul (p := B * Real.exp (-(b * l ^ (1 / 4 : ℝ)))) (by positivity)]
        apply mul_le_mul' _ le_rfl
        refine (measure_mono hsub).trans ((ht l hl₀).trans (ENNReal.ofReal_le_ofReal ?_))
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl₀ (by linarith) (by norm_num)) hb.le))) hB

end FPPCurvature
