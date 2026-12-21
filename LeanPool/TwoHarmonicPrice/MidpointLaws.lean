/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.C201PhysicalModel

public import LeanPool.TwoHarmonicPrice.MidpointDoubling
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The normalized one-leg and two-leg laws of the midpoint experiment

The one-leg laws are the two opposite exponential tilts. Products use the
reversed past as the first coordinate and the future as the second.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory

namespace C201.AppendixB

theorem continuous_midpointWeight : Continuous midpointWeight :=
  continuous_sinhc.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'

theorem midpointWeight_eq (t : ℝ) : midpointWeight t = if t = 0 then 1 else Real.tanh t / t := by
  by_cases ht : t = 0
  · simp [ht, midpointWeight]
  simp only [ht, ite_false, midpointWeight, sinhc_of_ne_zero ht, Real.tanh_eq_sinh_div_cosh]
  rw [div_div, div_div, mul_comm t]

@[simp]
theorem midpointWeight_abs (t : ℝ) : midpointWeight |t| = midpointWeight t := by
  rw [midpointWeight, midpointWeight, sinhc_abs, Real.cosh_abs]

theorem midpointWeight_nonneg (t : ℝ) : 0 ≤ midpointWeight t := by
  have h :=
    monotoneOn_sinhc (show 0 ∈ Set.Ici (0 : ℝ) from le_rfl)
      (show |t| ∈ Set.Ici (0 : ℝ) from abs_nonneg t) (abs_nonneg t)
  rw [sinhc_zero, sinhc_abs] at h
  exact div_nonneg (zero_le_one.trans h) (Real.cosh_pos t).le

theorem midpointWeight_le_one (t : ℝ) : midpointWeight t ≤ 1 :=
  (div_le_one (Real.cosh_pos t)).mpr (sinhc_le_cosh t)

variable {α : Type*} [MeasurableSpace α]

/-- Exponential tilt with density exp N relative to the geometric-mean carrier. -/
def midpointTilt (carrier : Measure α) (N : α → ℝ) : Measure α :=
  carrier.withDensity fun x => ENNReal.ofReal (Real.exp (N x))

/-- The symmetric one-leg observation law, formed from the two opposite tilts. -/
def midpointMixture (carrier : Measure α) (N : α → ℝ) : Measure α :=
  ENNReal.ofReal (1 / 2 : ℝ) • (midpointTilt carrier N + midpointTilt carrier (fun x => -N x))

private theorem measurable_expDensity {N : α → ℝ} (hN : Measurable N) :
    Measurable (fun x => ENNReal.ofReal (Real.exp (N x))) :=
  (Real.continuous_exp.measurable.comp hN).ennreal_ofReal

private theorem midpointTilt_univ (carrier : Measure α) (N : α → ℝ)
    (hI : Integrable (fun x => Real.exp (N x)) carrier) :
    midpointTilt carrier N Set.univ = ENNReal.ofReal (∫ x, Real.exp (N x) ∂carrier) := by
  rw [midpointTilt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal hI]
  exact Eventually.of_forall fun x => (Real.exp_pos _).le

/-- Both opposite exponential tilts of the carrier are native probability measures. -/
theorem midpointTilt_probabilities (carrier : Measure α) (N : α → ℝ) (hN : Measurable N)
    (hC : Integrable (fun x => Real.cosh (N x)) carrier)
    (hCnorm : (∫ x, Real.cosh (N x) ∂carrier) = 1)
    (hSnorm : (∫ x, Real.sinh (N x) ∂carrier) = 0) :
    IsProbabilityMeasure (midpointTilt carrier N) ∧
      IsProbabilityMeasure (midpointTilt carrier (fun x => -N x)) := by
  have hS : Integrable (fun x => Real.sinh (N x)) carrier := by
    refine
      hC.mono' (Real.continuous_sinh.measurable.comp hN).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.abs_sinh, ← Real.cosh_abs (x := N x)]
    exact (Real.sinh_lt_cosh (x := |N x|)).le
  have hplus : Integrable (fun x => Real.exp (N x)) carrier := by
    rw [show (fun x => Real.exp (N x)) = (fun x => Real.cosh (N x) + Real.sinh (N x)) from
        funext fun x => (Real.cosh_add_sinh (x := N x)).symm]
    exact hC.add hS
  have hminus : Integrable (fun x => Real.exp (-N x)) carrier := by
    rw [show (fun x => Real.exp (-N x)) = (fun x => Real.cosh (N x) - Real.sinh (N x)) from
        funext fun x => (Real.cosh_sub_sinh (x := N x)).symm]
    exact hC.sub hS
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · rw [midpointTilt_univ _ _ hplus]
    simp only [← Real.cosh_add_sinh, integral_add hC hS, hCnorm, hSnorm, add_zero,
      ENNReal.ofReal_one]
  · rw [midpointTilt_univ _ _ hminus]
    simp only [← Real.cosh_sub_sinh, integral_sub hC hS, hCnorm, hSnorm, sub_zero,
      ENNReal.ofReal_one]

theorem midpointMixture_eq_withDensity (carrier : Measure α) (N : α → ℝ) (hN : Measurable N) :
    midpointMixture carrier N =
      carrier.withDensity fun x => ENNReal.ofReal (Real.cosh (N x)) := by
  have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (-N x))) :=
    measurable_expDensity (show Measurable (fun x => -N x) from hN.neg)
  unfold midpointMixture midpointTilt
  rw [← withDensity_add_left (measurable_expDensity hN), ←
    withDensity_smul _ ((measurable_expDensity hN).add hm)]
  congr 1
  funext x
  change
    ENNReal.ofReal (1 / 2 : ℝ) *
        (ENNReal.ofReal (Real.exp (N x)) + ENNReal.ofReal (Real.exp (-N x))) =
      ENNReal.ofReal (Real.cosh (N x))
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ←
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.cosh_eq]
  congr 1
  ring

/-- The weights match as measures on all measurable sets. -/
theorem midpointWeight_measure (carrier : Measure α) (N : α → ℝ) (hN : Measurable N) :
    (midpointMixture carrier N).withDensity (fun x => ENNReal.ofReal (midpointWeight (N x))) =
      carrier.withDensity (fun x => ENNReal.ofReal (sinhc (N x))) := by
  have hc : Measurable (fun x => ENNReal.ofReal (Real.cosh (N x))) :=
    (Real.continuous_cosh.measurable.comp hN).ennreal_ofReal
  have hw : Measurable (fun x => ENNReal.ofReal (midpointWeight (N x))) :=
    (continuous_midpointWeight.measurable.comp hN).ennreal_ofReal
  rw [midpointMixture_eq_withDensity _ _ hN, ← withDensity_mul _ hc hw]
  congr 1
  funext x
  change
    ENNReal.ofReal (Real.cosh (N x)) * ENNReal.ofReal (midpointWeight (N x)) =
      ENNReal.ofReal (sinhc (N x))
  rw [← ENNReal.ofReal_mul (Real.cosh_pos _).le]
  congr 1
  exact mul_div_cancel₀ _ (Real.cosh_pos _).ne'

/-- The Bochner integral of a weighted observable under the symmetric law equals
the hyperbolic-sinc integral of that same observable on the carrier. -/
theorem midpointWeight_integral (carrier : Measure α) (N g : α → ℝ) (hN : Measurable N) :
    (∫ x, midpointWeight (N x) * g x ∂(midpointMixture carrier N)) =
      ∫ x, sinhc (N x) * g x ∂carrier := by
  have hc : Measurable (fun x => ENNReal.ofReal (Real.cosh (N x))) :=
    (Real.continuous_cosh.measurable.comp hN).ennreal_ofReal
  rw [midpointMixture_eq_withDensity _ _ hN,
    integral_withDensity_eq_integral_toReal_smul hc
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top) _]
  apply integral_congr_ae
  exact
    Eventually.of_forall fun x => by
      change
        (ENNReal.ofReal (Real.cosh (N x))).toReal • (midpointWeight (N x) * g x) =
          sinhc (N x) * g x
      rw [ENNReal.toReal_ofReal (Real.cosh_pos _).le, smul_eq_mul, ← mul_assoc]
      congr 1
      exact mul_div_cancel₀ _ (Real.cosh_pos _).ne'

/-- With coordinates (reversed past, future), opposite signed tilts have
geometric-mean carrier given by the literal product of the one-leg carriers. -/
theorem midpointTilt_prod (carrier : Measure α) [IsFiniteMeasure carrier] (N : α → ℝ)
    (hN : Measurable N) :
    (midpointTilt carrier (fun x => -N x)).prod (midpointTilt carrier N) =
      midpointTilt (carrier.prod carrier) (fun p => N p.2 - N p.1) := by
  have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (-N x))) :=
    measurable_expDensity (show Measurable (fun x => -N x) from hN.neg)
  unfold midpointTilt
  rw [prod_withDensity hm (measurable_expDensity hN)]
  congr 1
  funext p
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

theorem midpointTilt_prod_reverse (carrier : Measure α) [IsFiniteMeasure carrier] (N : α → ℝ)
    (hN : Measurable N) :
    (midpointTilt carrier N).prod (midpointTilt carrier (fun x => -N x)) =
      midpointTilt (carrier.prod carrier) (fun p => -(N p.2 - N p.1)) := by
  simpa only [neg_neg, neg_sub_neg, neg_sub] using
    midpointTilt_prod carrier (fun x => -N x) hN.neg

/-- The native RN derivative of the exponential tilt relative to its carrier. -/
theorem midpointTilt_rnDeriv (carrier : Measure α) [IsFiniteMeasure carrier] (N : α → ℝ)
    (hN : Measurable N) :
    (midpointTilt carrier N).rnDeriv carrier =ᵐ[carrier] fun x =>
      ENNReal.ofReal (Real.exp (N x)) :=
  Measure.rnDeriv_withDensity _ (measurable_expDensity hN)

/-- The geometric mean of the two native density functions is one on the carrier,
and their signed log-ratio divided by two is the coordinate N.
Applied with the product identities, this gives the actual two-leg readback. -/
theorem midpointTilt_density_readback (carrier : Measure α) [IsFiniteMeasure carrier]
    (N : α → ℝ) (hN : Measurable N) :
    ∀ᵐ x ∂carrier,
      Real.sqrt
            (((midpointTilt carrier N).rnDeriv carrier x).toReal *
              ((midpointTilt carrier (fun y => -N y)).rnDeriv carrier x).toReal) =
          1 ∧
        Real.log
              (((midpointTilt carrier N).rnDeriv carrier x).toReal /
                ((midpointTilt carrier (fun y => -N y)).rnDeriv carrier x).toReal) /
            2 =
          N x := by
  filter_upwards [midpointTilt_rnDeriv carrier N hN,
    midpointTilt_rnDeriv carrier (fun y => -N y) hN.neg] with x hp hn
  rw [hp, hn, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]
  constructor
  · rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, Real.sqrt_one]
  · rw [← Real.exp_sub, Real.log_exp]
    ring

/-- Midpoint doubling stated in the actual one-leg and two-leg symmetric laws. -/
theorem midpointDoubling_symmetricLaw (carrier : Measure α) [IsFiniteMeasure carrier]
    (N Z : α → ℝ) (hN : Measurable N) (hZ : Measurable Z)
    (hC : Integrable (fun x => Real.cosh (N x)) carrier)
    (hCnorm : (∫ x, Real.cosh (N x) ∂carrier) = 1)
    (hSnorm : (∫ x, Real.sinh (N x) ∂carrier) = 0)
    (hZ₂ : Integrable (fun x => Real.cosh (N x) * Z x ^ 2) carrier) :
    (∫ p : α × α,
        midpointWeight (N p.2 - N p.1) *
          (Z p.2 - Z p.1) ^
            2 ∂(midpointMixture (carrier.prod carrier) (fun p => N p.2 - N p.1))) ≤
      2 * (∫ x, midpointWeight (N x) * Z x ^ 2 ∂(midpointMixture carrier N)) -
        2 * (∫ x, midpointWeight (N x) * Z x ∂(midpointMixture carrier N)) ^ 2 := by
  rw [midpointWeight_integral (carrier.prod carrier) (fun p => N p.2 - N p.1)
      (fun p => (Z p.2 - Z p.1) ^ 2) ((hN.comp measurable_snd).sub (hN.comp measurable_fst)),
    midpointWeight_integral _ _ (fun x => Z x ^ 2) hN, midpointWeight_integral _ _ Z hN]
  exact (midpointDoubling_integral carrier N Z hN hZ hC hCnorm hSnorm hZ₂).2

end C201.AppendixB
