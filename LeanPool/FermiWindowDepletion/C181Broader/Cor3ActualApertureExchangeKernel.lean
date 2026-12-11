/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq22ActualAngularScalingKernel
import all LeanPool.C182DirectionalRank.Fredholm.OrderedGram
import all LeanPool.C182DirectionalRank.Fredholm.FiniteDeterminant
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Finite native angular Fourier exchange by Leibniz expansion
The exchange acts on each ordered Fredholm coefficient and retains the
original angular phase and Haar normalization.
-/
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Pointwise InnerProductSpace
namespace C181Broader
open PhysicalKernelDeterminant C182Fredholm

private def cor3ExchangePhase {d n : ℕ} (σ : Equiv.Perm (Fin n))
    (q p : Fin n → PhysicalSpace d) : ℂ :=
  Complex.exp ((↑(∑ i : Fin n, inner ℝ (p i) (q (σ i)-q i)) : ℂ) * Complex.I)

private theorem cor3_exchange_phase_symm {d n : ℕ} (σ : Equiv.Perm (Fin n))
    (q p : Fin n → PhysicalSpace d) :
    cor3ExchangePhase σ q p = cor3ExchangePhase σ⁻¹ p q := by
  unfold cor3ExchangePhase
  have hi : (∑ i : Fin n, inner ℝ (p i) (q (σ i)-q i)) =
      ∑ i : Fin n, inner ℝ (q i) (p (σ⁻¹ i)-p i) := by
    simp only [inner_sub_right, Finset.sum_sub_distrib]
    congr 1
    · have e := Equiv.sum_comp σ (fun i : Fin n ↦ inner ℝ (q i) (p (σ⁻¹ i)))
      have inv (i : Fin n) : σ⁻¹ (σ i) = i := σ.symm_apply_apply i
      calc
        (∑ i : Fin n, inner ℝ (p i) (q (σ i))) =
          ∑ i : Fin n, inner ℝ (q (σ i)) (p (σ⁻¹ (σ i))) :=
          Finset.sum_congr rfl (fun i _ ↦ by rw [inv, real_inner_comm])
        _ = _ := e
    · exact Finset.sum_congr rfl (fun i _ ↦ real_inner_comm _ _)
  rw [hi]

private theorem cor3_exchange_phase_integrable {d n : ℕ} (σ : Equiv.Perm (Fin n))
    (μ ν : Measure (Fin n → PhysicalSpace d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (Function.uncurry (cor3ExchangePhase σ)) (μ.prod ν) := by
  refine Integrable.of_bound ?_ 1 ?_
  · apply Continuous.aestronglyMeasurable
    unfold Function.uncurry cor3ExchangePhase
    fun_prop
  · exact ae_of_all _ (fun qp ↦ by simp only [Function.uncurry, cor3ExchangePhase,
      Complex.norm_exp_ofReal_mul_I, le_refl])

private theorem cor3_exchange_product_terms {d n : ℕ} (F : Set (PhysicalSpace d))
    (σ : Equiv.Perm (Fin n)) (q : Fin n → PhysicalSpace d) :
    (∏ i : Fin n, eq10AngularCountKernel F (q (σ i)) (q i)) =
    ((↑(((2 * Real.pi)^d)⁻¹) : ℂ)^n) *
      ∫ p, cor3ExchangePhase σ q p ∂Measure.pi (fun _ : Fin n => volume.restrict F) := by
  unfold eq10AngularCountKernel
  simp_rw [Complex.real_smul, Finset.prod_mul_distrib]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← integral_fin_nat_prod_eq_prod]
  congr 1
  apply integral_congr_ae
  apply ae_of_all _
  intro p
  change (∏ i : Fin n, Complex.exp (↑(inner ℝ (p i) (q (σ i)-q i)) * Complex.I)) =
    Complex.exp (↑(∑ i : Fin n, inner ℝ (p i) (q (σ i)-q i)) * Complex.I)
  rw [← Complex.exp_sum]
  apply congrArg Complex.exp
  rw [← Finset.sum_mul, Complex.ofReal_sum]

private theorem cor3_exchange_det_terms {d n : ℕ} (F : Set (PhysicalSpace d))
    (q : Fin n → PhysicalSpace d) :
    (Matrix.of (fun i j : Fin n ↦ eq10AngularCountKernel F (q i) (q j))).det =
    ((↑(((2 * Real.pi)^d)⁻¹) : ℂ)^n) *
      ∑ σ : Equiv.Perm (Fin n), (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) *
        (∫ p, cor3ExchangePhase σ q p ∂Measure.pi (fun _ : Fin n => volume.restrict F)) := by
  rw [Matrix.det_apply', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Matrix.of_apply, cor3_exchange_product_terms]
  ring

private theorem cor3_exchange_integrated_det {d n : ℕ} (F H : Set (PhysicalSpace d))
    [IsFiniteMeasure ((volume : Measure (PhysicalSpace d)).restrict F)]
    [IsFiniteMeasure ((volume : Measure (PhysicalSpace d)).restrict H)] :
    (∫ q : Fin n → PhysicalSpace d,
      ((Matrix.of (fun i j : Fin n ↦ eq10AngularCountKernel F (q i) (q j))).det).re
        ∂Measure.pi (fun _ : Fin n => volume.restrict H)) =
    (((2 * Real.pi)^d)⁻¹)^n *
      (∑ σ : Equiv.Perm (Fin n), (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) *
        (∫ q, ∫ p, cor3ExchangePhase σ q p ∂Measure.pi (fun _ : Fin n => volume.restrict F)
          ∂Measure.pi (fun _ : Fin n => volume.restrict H))).re := by
  let μ := Measure.pi (fun _ : Fin n => (volume : Measure (PhysicalSpace d)).restrict H)
  let ν := Measure.pi (fun _ : Fin n => (volume : Measure (PhysicalSpace d)).restrict F)
  let term (σ : Equiv.Perm (Fin n)) (q : Fin n → PhysicalSpace d) :=
    (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) * (∫ p, cor3ExchangePhase σ q p ∂ν)
  have hi (σ : Equiv.Perm (Fin n)) : Integrable (term σ) μ :=
    (cor3_exchange_phase_integrable σ μ ν).integral_prod_left.const_mul _
  have hsum : Integrable (fun q ↦ ∑ σ : Equiv.Perm (Fin n), term σ q) μ :=
    integrable_finsetSum _ (fun i _ ↦ hi i)
  simp_rw [cor3_exchange_det_terms, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  change (∫ q, (((2 * Real.pi)^d)⁻¹)^n * (∑ σ : Equiv.Perm (Fin n), term σ q).re ∂μ) =
    (((2 * Real.pi)^d)⁻¹)^n *
      (∑ σ : Equiv.Perm (Fin n), (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) *
        (∫ q, ∫ p, cor3ExchangePhase σ q p ∂ν ∂μ)).re
  have hr := integral_re hsum
  simp only [RCLike.re_eq_complex_re] at hr
  rw [integral_const_mul, hr, integral_finsetSum _ (fun i _ ↦ hi i)]
  unfold term
  simp_rw [integral_const_mul]

/-- Ordered Fredholm determinant integrals exchange their actual aperture
and momentum bodies, coefficient by coefficient, without replacing the
negative-field count law by independent factors. -/
theorem cor3_actual_configuration_det_exchange {d n : ℕ} (F H : Set (PhysicalSpace d))
    (hF : IsCompact F) (hH : IsCompact H) :
    (∫ q : Fin n → PhysicalSpace d,
      ((Matrix.of (fun i j : Fin n ↦ eq10AngularCountKernel F (q i) (q j))).det).re
        ∂Measure.pi (fun _ : Fin n => volume.restrict H)) =
    (∫ p : Fin n → PhysicalSpace d,
      ((Matrix.of (fun i j : Fin n ↦ eq10AngularCountKernel H (p i) (p j))).det).re
        ∂Measure.pi (fun _ : Fin n => volume.restrict F)) := by
  let : IsFiniteMeasure ((volume : Measure (PhysicalSpace d)).restrict F) :=
    isFiniteMeasure_restrict.mpr hF.measure_lt_top.ne
  let : IsFiniteMeasure ((volume : Measure (PhysicalSpace d)).restrict H) :=
    isFiniteMeasure_restrict.mpr hH.measure_lt_top.ne
  let μ := Measure.pi (fun _ : Fin n => (volume : Measure (PhysicalSpace d)).restrict H)
  let ν := Measure.pi (fun _ : Fin n => (volume : Measure (PhysicalSpace d)).restrict F)
  rw [cor3_exchange_integrated_det F H, cor3_exchange_integrated_det H F]
  congr 2
  let e : Equiv.Perm (Equiv.Perm (Fin n)) := ⟨Inv.inv, Inv.inv, inv_inv, inv_inv⟩
  rw [← Equiv.sum_comp e (fun σ : Equiv.Perm (Fin n) ↦ (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) *
    (∫ p, ∫ q, cor3ExchangePhase σ p q ∂μ ∂ν))]
  apply Finset.sum_congr rfl
  intro σ _
  change (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) * (∫ q, ∫ p, cor3ExchangePhase σ q p ∂ν ∂μ) =
    (↑(↑(Equiv.Perm.sign σ⁻¹) : ℤ) : ℂ) * (∫ p, ∫ q, cor3ExchangePhase σ⁻¹ p q ∂μ ∂ν)
  rw [Equiv.Perm.sign_inv, integral_integral_swap (cor3_exchange_phase_integrable σ μ ν)]
  simp only [cor3_exchange_phase_symm σ]

/-- Exact all-z Fourier exchange for the unchanged physical angular
Fredholm series on compact aperture/sea pairs. -/
theorem cor3_actual_angular_series_exchange {d : ℕ} (F H : Set (PhysicalSpace d))
    (hF : IsCompact F) (hH : IsCompact H) (z : ℝ) :
    eq10AngularSeries F H z = eq10AngularSeries H F z := by
  unfold eq10AngularSeries
  apply tsum_congr
  intro n
  congr 1
  unfold coefficient
  congr 1
  exact cor3_actual_configuration_det_exchange F H hF hH

end C181Broader
