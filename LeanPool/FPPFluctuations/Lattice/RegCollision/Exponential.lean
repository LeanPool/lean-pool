/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# An exponential lower bound for collision mass

Jensen under the normalized posterior density and Cauchy–Schwarz under the
original measure give the two factors in the collision bound.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem regCollision_integrable_weight {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {p f : Ω → ℝ} (hp : Measurable p)
    (hb : ∀ᵐ x ∂ν, 0 ≤ p x ∧ p x ≤ 1) (hf : Integrable f ν) :
    Integrable (fun x => p x * f x) ν := by
  apply hf.mono (hp.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [hb] with x hx
  change ‖p x * f x‖ ≤ ‖f x‖
  rw [norm_mul, Real.norm_of_nonneg hx.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hx.2

private theorem regCollision_exp_jensen {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {p f : Ω → ℝ} (hp : Measurable p)
    (hb : ∀ᵐ x ∂ν, 0 ≤ p x ∧ p x ≤ 1) (hpint : Integrable p ν)
    (hf : Integrable f ν) (he : Integrable (fun x => Real.exp (f x)) ν)
    (ha : 0 < ∫ x, p x ∂ν) :
    (∫ x, p x ∂ν) * Real.exp ((∫ x, p x * f x ∂ν) / (∫ x, p x ∂ν)) ≤
      ∫ x, p x * Real.exp (f x) ∂ν := by
  let a := ∫ x, p x ∂ν
  let d : Ω → ℝ≥0∞ := fun x => ENNReal.ofReal (p x / a)
  have hd : Measurable d := (hp.div_const a).ennreal_ofReal
  have hdtop : ∀ᵐ x ∂ν, d x < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hda : ∀ᵐ x ∂ν, 0 ≤ p x / a := hb.mono fun _ hx => div_nonneg hx.1 ha.le
  let : IsProbabilityMeasure (ν.withDensity d) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change (∫⁻ x, ENNReal.ofReal (p x / a) ∂ν) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal (hpint.div_const a) hda,
      integral_div, div_self ha.ne', ENNReal.ofReal_one]
  have hprod (g : Ω → ℝ) :
      (fun x => (d x).toReal • g x) =ᵐ[ν] fun x => (p x * g x) / a := by
    filter_upwards [hda] with x hx
    dsimp [d]
    rw [ENNReal.toReal_ofReal hx, div_mul_eq_mul_div]
  have hint (g : Ω → ℝ) (hg : Integrable g ν) : Integrable g (ν.withDensity d) :=
    (integrable_withDensity_iff_integrable_smul' hd hdtop).2
      (((regCollision_integrable_weight hp hb hg).div_const a).congr (hprod g).symm)
  have heq (g : Ω → ℝ) :
      (∫ x, g x ∂ν.withDensity d) = (∫ x, p x * g x ∂ν) / a := by
    rw [integral_withDensity_eq_integral_toReal_smul hd hdtop, integral_congr_ae (hprod g),
      integral_div]
  have h := convexOn_exp.map_integral_le (μ := ν.withDensity d)
    Real.continuous_exp.continuousOn isClosed_univ (ae_of_all _ fun _ => mem_univ _)
    (hint f hf) (hint _ he)
  change Real.exp (∫ x, f x ∂ν.withDensity d) ≤ ∫ x, Real.exp (f x) ∂ν.withDensity d at h
  rw [heq f, heq (fun x => Real.exp (f x))] at h
  rw [mul_comm]
  exact (le_div_iff₀ ha).1 h

private theorem regCollision_sq_integral_mul_le {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {p q : Ω → ℝ} (hp : Measurable p)
    (hp₀ : 0 ≤ᵐ[ν] p) (hp₂ : Integrable (fun x => p x ^ 2) ν)
    (hq : Integrable q ν) (hq₀ : ∀ x, 0 ≤ q x) :
    (∫ x, p x * Real.sqrt (q x) ∂ν) ^ 2 ≤
      (∫ x, p x ^ 2 ∂ν) * (∫ x, q x ∂ν) := by
  have hq₂ : Integrable (fun x => Real.sqrt (q x) ^ 2) ν := by
    simpa only [Real.sq_sqrt (hq₀ _)] using hq
  have hpLp := (memLp_two_iff_integrable_sq hp.aestronglyMeasurable).2 hp₂
  have hqLp := (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hq.aestronglyMeasurable)).2 hq₂
  have hc : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hc hp₀
    (ae_of_all _ fun x => Real.sqrt_nonneg (q x))
    (by simpa using hpLp) (by simpa using hqLp)
  norm_num only [Real.rpow_two, one_div, ← Real.sqrt_eq_rpow] at h
  simp only [Real.sq_sqrt (hq₀ _)] at h
  have h0 := integral_nonneg_of_ae (hp₀.mono fun x hx => mul_nonneg hx (Real.sqrt_nonneg (q x)))
  have hs := pow_le_pow_left₀ h0 h 2
  rwa [mul_pow, Real.sq_sqrt (integral_nonneg fun x => sq_nonneg (p x)),
    Real.sq_sqrt (integral_nonneg hq₀)] at hs

/-- Collision mass times the exponential moment controls the square of the posterior mass. -/
theorem regCollision_exponential_inequality {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] {p H : Ω → ℝ} {lam : ℝ}
    (hp : Measurable p) (hb : ∀ᵐ x ∂ν, 0 ≤ p x ∧ p x ≤ 1)
    (hH : Integrable H ν) (he : Integrable (fun x => Real.exp (-lam * H x)) ν)
    (ha : 0 < ∫ x, p x ∂ν) :
    (∫ x, p x ∂ν) ^ 2 * Real.exp (-lam * (∫ x, p x * H x ∂ν) / (∫ x, p x ∂ν)) ≤
      (∫ x, p x ^ 2 ∂ν) * (∫ x, Real.exp (-lam * H x) ∂ν) := by
  let a := ∫ x, p x ∂ν
  let q := fun x => Real.exp (-lam * H x)
  let f := fun x => (-lam / 2) * H x
  have hpint : Integrable p ν := by
    apply (integrable_const (1 : ℝ)).mono hp.aestronglyMeasurable
    filter_upwards [hb] with x hx using by simpa [Real.norm_of_nonneg hx.1] using hx.2
  have hp₂ : Integrable (fun x => p x ^ 2) ν := by
    simpa only [pow_two] using regCollision_integrable_weight hp hb hpint
  have hq₀ (x : Ω) : 0 ≤ q x := (Real.exp_pos _).le
  have hsqrt (x : Ω) : Real.sqrt (q x) = Real.exp (f x) := by
    have hh : q x = Real.exp (f x) ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      dsimp [q, f]
      ring_nf
    rw [hh, Real.sqrt_sq (Real.exp_pos _).le]
  have hef : Integrable (fun x => Real.exp (f x)) ν := by
    apply ((integrable_const (1 : ℝ)).add he).mono'
      (Real.measurable_exp.comp_aemeasurable (hH.const_mul (-lam /
        2)).aemeasurable).aestronglyMeasurable
    apply ae_of_all
    intro x
    change ‖Real.exp (f x)‖ ≤ 1 + q x
    rw [← hsqrt, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    nth_rw 2 [← Real.sq_sqrt (hq₀ x)]
    nlinarith only [sq_nonneg (Real.sqrt (q x) - 1)]
  have hj := regCollision_exp_jensen hp hb hpint (hH.const_mul (-lam / 2)) hef ha
  change a * Real.exp ((∫ x, p x * f x ∂ν) / a) ≤ _ at hj
  have hc := regCollision_sq_integral_mul_le hp (hb.mono fun _ hx => hx.1) hp₂ he hq₀
  change (∫ x, p x * Real.sqrt (q x) ∂ν) ^ 2 ≤ _ at hc
  simp only [hsqrt] at hc
  have hj₂ := pow_le_pow_left₀ (mul_nonneg ha.le (Real.exp_pos _).le) hj 2
  rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add] at hj₂
  have hfmean : (∫ x, p x * f x ∂ν) = (-lam / 2) * (∫ x, p x * H x ∂ν) := by
    rw [← integral_const_mul]
    congr 1
    funext x
    dsimp [f]
    ring
  rw [hfmean, show (-lam / 2 * (∫ x, p x * H x ∂ν)) / a +
    (-lam / 2 * (∫ x, p x * H x ∂ν)) / a = -lam * (∫ x, p x * H x ∂ν) / a by ring] at hj₂
  exact hj₂.trans hc

end FPPLattice
