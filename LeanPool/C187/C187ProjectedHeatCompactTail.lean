/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187CompactHeatGroundComplement
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Positive gap decay after a bounded compact heat readout. -/

@[expose] public section

open Set MeasureTheory
open scoped NNReal InnerProductSpace

namespace C187.PassB

variable {H C : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- A bounded readout after the ground-subtracted positive-gap heat is Bochner
integrable in positive time with an explicit exponential upper-tail bound.
The readout can be the spatial heat into `C(K)` at the second smoothing time. -/
theorem projected_compact_heat_integrable_tail (R : H →L[ℝ] H)
    (hc : IsCompactOperator R) (hs : R.IsSymmetric) (s E₀ Δ : ℝ) (hΔ : 0 < Δ)
    (Q : H →L[ℝ] C) (x : H)
    (hBound : ∀ t : ℝ≥0,
      ‖compactResolventHeat R hc hs s t x‖ ≤ Real.exp (-(t : ℝ) * (E₀ + Δ)) * ‖x‖) :
    let B (t : ℝ) := Q (Real.exp (t * E₀) • compactResolventHeat R hc hs s t.toNNReal x)
    IntegrableOn B (Ioi (0 : ℝ)) ∧ ∀ T : ℝ, 0 ≤ T →
      ‖∫ t in Ioi T, B t‖ ≤ (‖Q‖ * ‖x‖) * (Real.exp (-Δ * T) / Δ) := by
  intro B
  have hCont : Continuous B := Q.continuous.comp
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).smul
      ((continuous_compactResolventHeat_apply R hc hs s x).comp continuous_real_toNNReal))
  have hNorm (t : ℝ) (ht : 0 ≤ t) : ‖B t‖ ≤ (‖Q‖ * ‖x‖) * Real.exp (-Δ * t) := by
    have hExp : Real.exp (t * E₀) * Real.exp (-t * (E₀ + Δ)) = Real.exp (-Δ * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    change ‖Q (Real.exp (t * E₀) • compactResolventHeat R hc hs s t.toNNReal x)‖ ≤ _
    refine (Q.le_opNorm _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h := hBound t.toNNReal
    rw [Real.coe_toNNReal t ht] at h
    calc
      _ ≤ ‖Q‖ * (Real.exp (t * E₀) * (Real.exp (-t * (E₀ + Δ)) * ‖x‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le) Q.opNorm_nonneg
      _ = (‖Q‖ * ‖x‖) * (Real.exp (t * E₀) * Real.exp (-t * (E₀ + Δ))) := by ring
      _ = _ := by rw [hExp]
  have hExpInt (T : ℝ) : IntegrableOn (fun t => (‖Q‖ * ‖x‖) * Real.exp (-Δ * t)) (Ioi T) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hΔ) T).const_mul _
  have hInt (T : ℝ) (hT : 0 ≤ T) : IntegrableOn B (Ioi T) :=
    (hExpInt T).mono' hCont.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => hNorm t (hT.trans ht.le))
  refine ⟨hInt 0 le_rfl, fun T hT => ?_⟩
  calc
    _ ≤ ∫ t in Ioi T, ‖B t‖ := norm_integral_le_integral_norm B
    _ ≤ ∫ t in Ioi T, (‖Q‖ * ‖x‖) * Real.exp (-Δ * t) :=
      integral_mono_ae (hInt T hT).norm (hExpInt T)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => hNorm t (hT.trans ht.le))
    _ = _ := by rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hΔ), div_neg,
        neg_div, neg_neg]

end C187.PassB
