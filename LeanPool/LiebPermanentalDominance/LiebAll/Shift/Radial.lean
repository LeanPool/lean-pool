/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Factor
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.LogGain
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Propagating lower bounds on radial moments from right to left -/

public section
namespace Lieb.Shift
open MeasureTheory Real Set Filter Topology

variable {a b : ℝ} {f : ℝ → ℝ}

/-- Measurability and uniform boundedness on the nonnegative real axis. -/
@[expose] def Controlled (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → ‖f x‖ ≤ C

/-- The tail integral of a function against the polynomially weighted exponential density. -/
@[expose] noncomputable def moment (f : ℝ → ℝ) (k : ℕ) (a : ℝ) :=
  ∫ x in Ioi a, x^k * exp (-x) * f x

theorem Controlled.integ (hf : Controlled f) (ha : 0 ≤ a) (k : ℕ) :
    IntegrableOn (fun x => x^k * exp (-x) * f x) (Ioi a) := by
  obtain ⟨hm,C,hc⟩ := hf
  refine (((Scalar.gamma_integrable k).mono_set (Ioi_subset_Ioi ha)).mul_const C).mono'
    (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 < x := ha.trans_lt hx
  rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ x^k * exp (-x))]
  exact mul_le_mul_of_nonneg_left (hc x hx'.le) (by positivity)

theorem Controlled.radial (hf : Controlled f) (h : ∀ k, 0 ≤ moment f k 0) :
    Gaussian.Radial f := by
  obtain ⟨hm,C,hc⟩ := hf
  constructor
  · exact hm
  · intro n
    refine ((integrable_norm_pow_stdComplexGaussianOne n).mul_const C).mono'
      (by apply Measurable.aestronglyMeasurable; fun_prop) (ae_of_all _ fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖z‖^n)]
    exact mul_le_mul_of_nonneg_left (hc _ (sq_nonneg _)) (by positivity)
  · intro k
    simp_rw [show ∀ z : ℂ, ‖z‖^(2*k) = (‖z‖^2)^k from fun z => pow_mul _ _ _]
    rw [Scalar.radial_sq (fun x => x^k*f x)]
    exact (h k).trans_eq (integral_congr_ae (ae_of_all _ fun x => mul_right_comm _ _ _))

theorem split_tail {g : ℝ → ℝ} (hab : a ≤ b) (hi : IntegrableOn g (Ioi a)) :
    ∫ x in Ioi a, g x = (∫ x in Ioc a b, g x) + ∫ x in Ioi b, g x := by
  have hd : Disjoint (Ioc a b) (Ioi b) := disjoint_left.mpr fun _ hx hy => (not_lt.mpr hx.2) hy
  rw [← setIntegral_union hd measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
    (hi.mono_set (Ioi_subset_Ioi hab)), Ioc_union_Ioi_eq_Ioi hab]

theorem zero_weight (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ x in Ioc a b, exp (-x) = exp (-a) - exp (-b) := by
  have hi : IntegrableOn (fun x : ℝ => exp (-x)) (Ioi a) := by
    simpa using (Scalar.gamma_integrable 0).mono_set (Ioi_subset_Ioi ha)
  exact eq_sub_of_add_eq (by rw [← integral_exp_neg_Ioi b, ← split_tail hab hi,
    integral_exp_neg_Ioi])

theorem first_tail (ha : 0 ≤ a) :
    ∫ x in Ioi a, x * exp (-x) = (1+a)*exp (-a) := by
  have hd (x : ℝ) (_ : x ∈ Ici a) :
      HasDerivAt (fun y => -(1+y)*exp (-y)) (x*exp (-x)) x := by
    convert (((hasDerivAt_id' x).const_add 1).neg.mul (hasDerivAt_id' x).neg.exp) using 1
    simp only [Pi.neg_apply]
    ring
  have hi : IntegrableOn (fun x => x*exp (-x)) (Ioi a) := by
    simpa using (Scalar.gamma_integrable 1).mono_set (Ioi_subset_Ioi ha)
  have ht : Tendsto (fun x => -(1+x)*exp (-x)) atTop (𝓝 0) := by
    simpa [add_mul, pow_one, neg_mul] using
      (tendsto_exp_neg_atTop_nhds_zero.add (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht]
  ring

theorem first_weight (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ x in Ioc a b, x*exp (-x) = (1+a)*exp (-a) - (1+b)*exp (-b) := by
  have hi : IntegrableOn (fun x => x*exp (-x)) (Ioi a) := by
    simpa using (Scalar.gamma_integrable 1).mono_set (Ioi_subset_Ioi ha)
  rw [← first_tail ha, ← first_tail (ha.trans hab), split_tail hab hi, add_sub_cancel_right]

end Lieb.Shift
