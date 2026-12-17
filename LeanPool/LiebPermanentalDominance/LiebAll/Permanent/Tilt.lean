/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Permanent.Principal

/-! # Jensen's inequality after a diagonal Gaussian tilt -/

public section

namespace Lieb.Frame
open Matrix Finset MeasureTheory
open scoped ComplexOrder
variable {n : ℕ} {p x : Fin n → ℝ}

/-- The expected logarithmic contribution of a tilted coordinate, with the endpoint at p = 1
explicit. -/
@[expose] noncomputable def gain (p y : ℝ) :=
  if p = 1 then Real.log y - Real.eulerMascheroniConstant
  else logGaussMoment (1-p) (p*y)

/-- The thinned quadratic factor of one frame row under a complex Gaussian argument. -/
@[expose] noncomputable def factor (p : ℝ) (w z : Fin n → ℂ) :=
  1 - p + p * ‖∑ j, w j * z j‖^2

/-- The coordinate density multiplier for the Gaussian variance change. -/
@[expose] noncomputable def tilt (x : Fin n → ℝ) (j : Fin n) (z : Fin n → ℂ) :=
  x j * Real.exp (-(x j - 1) * ‖z j‖^2)

theorem log_factor {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) {w : Fin n → ℂ}
    (hw : 0 < Phase.energy w) :
    (∀ᵐ z ∂stdComplexGaussian (Fin n), 0 < factor p w z) ∧
    Integrable (fun z => Real.log (factor p w z)) (stdComplexGaussian (Fin n)) ∧
      (∫ z, Real.log (factor p w z) ∂stdComplexGaussian (Fin n)) = gain p (Phase.energy w) := by
  unfold Phase.energy at hw
  rcases hu.eq_or_lt with rfl|hu
  · have h := integrable_and_integral_log_linear hw
    simp only [factor, sub_self, zero_add, one_mul, gain, ite_true]
    refine ⟨?_,h⟩
    filter_upwards [ae_linear_ne_zero hw] with z hz
    exact pow_pos (norm_pos_iff.mpr hz) _
  have hc := sub_pos.mpr hu
  have hF : Measurable fun z : ℂ => Real.log (1-p + p * ‖z‖^2) := by fun_prop
  have he (z : ℂ) : Real.log (1-p + p * ‖((Real.sqrt (∑ j, ‖w j‖^2) : ℝ) : ℂ) * z‖^2) =
      Real.log (1-p + (p * Phase.energy w) * ‖z‖^2) := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hw.le, ← mul_assoc]
    rfl
  unfold factor
  refine ⟨ae_of_all _ (fun z => by positivity), (integrable_comp_linear_iff w hF).mpr ?_, ?_⟩
  · simp_rw [he]
    exact integrable_log_add_mul_normSq hc (mul_nonneg hp hw.le)
  · rw [integral_comp_linear w hF, gain, ite_eq_right hu.ne]
    simp_rw [he]
    rfl

theorem log_tilt (hx : ∀ i, 0 < x i) (i : Fin n) :
    Integrable (fun z => Real.log (tilt x i z)) (stdComplexGaussian (Fin n)) ∧
    ∫ z, Real.log (tilt x i z) ∂stdComplexGaussian (Fin n) = Real.log (x i) - (x i - 1) := by
  have h := integral_normSq_coord (κ := Fin n) i
  have he (z : Fin n → ℂ) : Real.log (tilt x i z) = Real.log (x i) - (x i - 1) * ‖z i‖^2 := by
    rw [tilt, Real.log_mul (hx i).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  simp_rw [he]
  refine ⟨(integrable_const _).sub (h.1.const_mul _), ?_⟩
  rw [integral_sub (integrable_const _) (h.1.const_mul _), integral_const_mul, h.2]
  simp

theorem product_jensen {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F G : Fin n → Ω → ℝ) (hf : ∀ i, ∀ᵐ z ∂μ, 0 < F i z) (hg : ∀ i, ∀ᵐ z ∂μ, 0 < G i z)
    (hfi : ∀ i, Integrable (fun z => Real.log (F i z)) μ)
    (hgi : ∀ i, Integrable (fun z => Real.log (G i z)) μ)
    (hI : 0 < ∫ z, (∏ i, F i z) * ∏ i, G i z ∂μ) :
    (∑ i, ∫ z, Real.log (F i z) ∂μ) + (∑ i, ∫ z, Real.log (G i z) ∂μ) ≤
      Real.log (∫ z, (∏ i, F i z) * ∏ i, G i z ∂μ) := by
  let P := fun z => (∏ i, F i z) * ∏ i, G i z
  have hp : ∀ᵐ z ∂μ, 0 < P z := by
    filter_upwards [ae_all_iff.mpr hf, ae_all_iff.mpr hg] with z hz hu
    exact mul_pos (prod_pos fun i _ => hz i) (prod_pos fun i _ => hu i)
  have he : (fun z => Real.log (P z)) =ᵐ[μ]
      (fun z => (∑ i, Real.log (F i z)) + ∑ i, Real.log (G i z)) := by
    filter_upwards [ae_all_iff.mpr hf, ae_all_iff.mpr hg] with z hz hu
    unfold P
    rw [Real.log_mul (prod_pos fun i _ => hz i).ne' (prod_pos fun i _ => hu i).ne',
      Real.log_prod (fun i _ => (hz i).ne'), Real.log_prod (fun i _ => (hu i).ne')]
  have hf' := integrable_finsetSum univ fun i _ => hfi i
  have hg' := integrable_finsetSum univ fun i _ => hgi i
  have hj := integral_log_le_log_integral hp (Integrable.of_integral_ne_zero hI.ne')
    ((hf'.add hg').congr he.symm) hI
  rw [integral_congr_ae he, integral_add hf' hg', integral_finsetSum _ (fun i _ => hfi i),
    integral_finsetSum _ (fun i _ => hgi i)] at hj
  exact hj

end Lieb.Frame
