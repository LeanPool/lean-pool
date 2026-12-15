/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Moment bounds from a family of events controlling both the magnitude and the support. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace FPPCurvature

theorem loc_moment_of_tail
    {c θ r : ℝ} (hc : 0 < c) (hθ : 0 < θ) (hr : 0 < r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ), Measurable f →
      ∀ A : ℝ, 0 ≤ A →
      (∀ u : ℝ, 0 ≤ u → P {z | u < |f z|} ≤ ENNReal.ofReal (A * Real.exp (-(c * u ^ θ)))) →
      Integrable (fun z => |f z| ^ r) P ∧ ∫ z, |f z| ^ r ∂P ≤ A * M := by
  let g (u : ℝ) := r * (u ^ (r - 1) * Real.exp (-c * u ^ θ))
  have hg : IntegrableOn g (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < r - 1) hθ hc).const_mul r
  have hg₀ : 0 ≤ᵐ[volume.restrict (Ioi 0)] g := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    have hu' : 0 < u := hu
    dsimp [g]
    positivity
  let M := ∫ u in Ioi (0 : ℝ), g u
  refine ⟨M, integral_nonneg_of_ae hg₀, fun P f hf A hA ht => ?_⟩
  have hnon : ∀ᵐ z ∂P, 0 ≤ |f z| ^ r := ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hfabs : Measurable (fun z => |f z|) := continuous_abs.measurable.comp hf
  have hm : Measurable (fun z => |f z| ^ r) := hfabs.pow_const _
  have hAg : IntegrableOn (fun u => A * g u) (Ioi 0) := hg.const_mul _
  have hAg₀ : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun u => A * g u :=
    hg₀.mono fun _ h => mul_nonneg hA h
  have hfin : (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (A * g u)) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal hAg₀).1 hAg.hasFiniteIntegral
  have hbound : (∫⁻ z, ENNReal.ofReal (|f z| ^ r) ∂P) ≤
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (A * g u) := by
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul P (ae_of_all _ fun _ => abs_nonneg _)
      hfabs.aemeasurable hr]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (measurableSet_Ioi (a := (0 : ℝ))) fun u hu => ?_
    have hu' : 0 < u := hu
    refine (mul_le_mul' le_rfl (mul_le_mul' (ht u hu'.le) le_rfl)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hr.le]
    congr 1
    dsimp [g]
    ring_nf
  refine ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnon).2 (hbound.trans_lt hfin)⟩,
    ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnon hm.aestronglyMeasurable, show A * M =
    ∫ u in Ioi (0 : ℝ), A * g u by rw [integral_const_mul]]
  rw [integral_eq_lintegral_of_nonneg_ae hAg₀ hAg.aestronglyMeasurable]
  exact ENNReal.toReal_mono hfin.ne hbound

theorem loc_tail_split {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {C c θ D : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hθ : 0 < θ) (hD : 0 < D)
    {f : Ω → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (ht : ∀ a : ℝ, 1 ≤ a → ∀ u : ℝ, 0 ≤ u → (D * a ≤ u ∨ D * a ≤ R) →
      P {z | u < |f z|} ≤ ENNReal.ofReal (C * Real.exp (-(c * a ^ θ)))) :
    ∀ u : ℝ, 0 ≤ u →
      P {z | u < |f z|} ≤ ENNReal.ofReal
        ((max C 1 * Real.exp c * Real.exp (-(c / (2 * D ^ θ) * R ^ θ))) *
          Real.exp (-(c / (2 * D ^ θ) * u ^ θ))) := by
  intro u hu
  let a := max u R / D
  let b := c / (2 * D ^ θ)
  have ha₀ : 0 ≤ a := div_nonneg (hu.trans (le_max_left _ _)) hD.le
  have hDa : D * a = max u R := by dsimp [a]; field_simp
  have hsum : b * R ^ θ + b * u ^ θ ≤ c * a ^ θ := by
    have h₁ := Real.rpow_le_rpow hR (le_max_right u R) hθ.le
    have h₂ := Real.rpow_le_rpow hu (le_max_left u R) hθ.le
    have he : b * (max u R) ^ θ = c * a ^ θ / 2 := by
      dsimp [a, b]
      rw [Real.div_rpow (hu.trans (le_max_left _ _)) hD.le]
      have hp := Real.rpow_pos_of_pos hD θ
      field_simp
    calc
      _ ≤ b * (max u R) ^ θ + b * (max u R) ^ θ :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ (by dsimp [b]; positivity))
          (mul_le_mul_of_nonneg_left h₂ (by dsimp [b]; positivity))
      _ = _ := by rw [he]; ring
  change _ ≤ ENNReal.ofReal
    (max C 1 * Real.exp c * Real.exp (-(b * R ^ θ)) * Real.exp (-(b * u ^ θ)))
  rw [mul_assoc (max C 1), mul_assoc (max C 1), ← Real.exp_add, ← Real.exp_add]
  by_cases ha : 1 ≤ a
  · have hor : D * a ≤ u ∨ D * a ≤ R := by
      rw [hDa]
      rcases le_total u R with h | h
      · exact Or.inr (max_le h le_rfl)
      · exact Or.inl (max_le le_rfl h)
    refine (ht a ha u hu hor).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      (hC.trans (le_max_left _ _))
  · have hp : a ^ θ ≤ 1 := Real.rpow_le_one ha₀ (le_of_not_ge ha) hθ.le
    calc
      _ ≤ P univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal 1 := by rw [measure_univ, ENNReal.ofReal_one]
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (one_le_mul_of_one_le_of_one_le (le_max_right _ _) (Real.one_le_exp (by nlinarith)))

end FPPCurvature
