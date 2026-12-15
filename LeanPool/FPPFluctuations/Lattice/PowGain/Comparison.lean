/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowGain.LagIntegral
public import LeanPool.FPPFluctuations.Lattice.PowCopy.Defs
import Mathlib.MeasureTheory.Integral.Prod

/-! Marginalization of the predictable-copy saving before integration in the lag. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace FPPLattice

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem pow_gain_lag_expectation_le (X U : Ω → ℝ) (hX : Measurable X)
    (hXI : Integrable X P) (hUI : Integrable U P)
    (fill : Ω × Ω → Ω) (hf : MeasurePreserving fill (P.prod P) P)
    (L : Ω → ℝ≥0∞) (hL : Measurable L) (hLI : (∫⁻ ω, L ω ∂P) ≠ ⊤)
    (S : Set Ω) (hS : MeasurableSet S) (p : ℝ) (hp : 0 ≤ p)
    (hbase : ∀ᵐ ω ∂P, ∀ᵐ ξ ∂P, (X (fill (ω, ξ)) : EReal) ≤ (U ω : EReal) + ↑(L ω))
    (hsave : ∀ᵐ ω ∂P, ω ∈ S → ENNReal.ofReal p ≤
      P {ξ | X (fill (ω, ξ)) + 2 ≤ U ω + (L ω).toReal}) :
    (∫ ω, X ω ∂P) - (∫ ω, U ω ∂P) ≤ (∫ ω, (L ω).toReal ∂P) - 2 * p * P.real S := by
  let Y : Ω → ℝ := S.indicator (fun _ => 1)
  have hY : Integrable Y P := (integrable_const 1).indicator hS
  have hLreal := integrable_toReal_of_lintegral_ne_top hL.aemeasurable hLI
  have hcomp : Integrable (fun z => X (fill z)) (P.prod P) :=
    hf.integrable_comp_of_integrable hXI
  have hi := hcomp.integral_prod_left
  have h := integral_mono_ae hi ((hUI.add hLreal).sub (hY.const_mul (2 * p))) (by
    filter_upwards [hcomp.prod_right_ae, ae_lt_top hL hLI, hbase, hsave] with ω hint hn hb hs
    let b := U ω + (L ω).toReal
    have hb' : ∀ᵐ ξ ∂P, X (fill (ω, ξ)) ≤ b := by
      filter_upwards [hb] with ξ h
      rw [← EReal.coe_ennreal_toReal hn.ne, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
      exact h
    change (∫ ξ, X (fill (ω, ξ)) ∂P) ≤ b - 2 * p * Y ω
    by_cases hw : ω ∈ S
    · rw [show Y ω = 1 from indicator_of_mem hw _, mul_one]
      exact pow_gain_integral_min_le_of_saving _ hint b p hp hb' (hs hw)
        (measurableSet_le ((hX.comp (hf.measurable.comp measurable_prodMk_left)).add_const _)
          measurable_const)
    · rw [show Y ω = 0 from indicator_of_notMem hw _, mul_zero, sub_zero]
      simpa only [integral_const, probReal_univ, one_smul] using
        integral_mono_ae hint (integrable_const b) hb')
  have hXeq : (∫ ω, ∫ ξ, X (fill (ω, ξ)) ∂P ∂P) = ∫ ω, X ω ∂P := by
    rw [← integral_prod _ hcomp, ← MeasureTheory.integral_map hf.measurable.aemeasurable
      hX.aestronglyMeasurable, hf.map_eq]
  have hYeq : (∫ ω, Y ω ∂P) = P.real S := integral_indicator_one hS
  change _ ≤ (∫ ω, (U ω + (L ω).toReal) - 2 * p * Y ω ∂P) at h
  have hsum := integral_sub (hUI.add hLreal) (hY.const_mul (2 * p))
  simp only [Pi.add_apply] at hsum
  rw [hXeq, hsum, integral_add hUI hLreal, integral_const_mul, hYeq] at h
  linarith only [h]

end FPPLattice
