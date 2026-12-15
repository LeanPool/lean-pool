/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182TriadOp.Operator
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! # Products -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Function
open scoped ENNReal InnerProductSpace ComplexConjugate InnerProduct
namespace C182TriadOp

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem Kernel.operator_adjoint (K : Kernel X Y) :
    (K.operator μ ν)† = K.flip.operator ν μ := by
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_right ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_def, L2.inner_def]
  simp only [RCLike.inner_apply']
  calc
    (∫ y, conj (g y) * K.operator μ ν f y ∂ν) =
        ∫ y, conj (g y) * K.form f y ∂ν := by
      exact integral_congr_ae ((K.operator_rep f).mono
        (fun y h => congrArg (conj (g y) * ·) h))
    _ = ∫ y, ∫ x, conj (g y) * K.amp x y * f x ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards with y
      rw [Kernel.form, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      exact (mul_assoc ..).symm
    _ = ∫ x, ∫ y, conj (g y) * K.amp x y * f x ∂ν ∂μ := by
      apply integral_integral_swap
      have hg := (Lp.memLp g).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
      have hf := (Lp.memLp f).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
      refine ((hg.norm.const_mul K.cap).mul_prod hf.norm).mono' ?_ ?_
      · exact ((((Lp.stronglyMeasurable g).measurable.comp measurable_fst)
          |> Complex.continuous_conj.measurable.comp).mul
          (K.continuous.measurable.comp measurable_swap) |>.mul
          ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).aestronglyMeasurable
      · exact Eventually.of_forall fun z => by
          change ‖conj (g z.1) * K.amp z.2 z.1 * f z.2‖ ≤
            K.cap * ‖g z.1‖ * ‖f z.2‖
          simp only [norm_mul, Complex.norm_conj]
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left (K.norm_le z.2 z.1) (norm_nonneg _)).trans_eq (mul_comm ..))
            (norm_nonneg _)
    _ = ∫ x, conj (K.flip.form g x) * f x ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [Kernel.form, ← integral_conj, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with y
      simp only [Kernel.flip, map_mul, Complex.conj_conj]
      ring
    _ = _ := by
      exact integral_congr_ae ((K.flip.operator_rep g).symm.mono
        (fun x h => congrArg (fun a => conj a * f x) h))

/-- Ordered mode covariance from the columnwise Fourier-spin synthesis. -/
def Kernel.modeKernel (K : Kernel X Y) (ν : Measure Y) (p q : X) : ℂ :=
  ∫ y, conj (K.amp p y) * K.amp q y ∂ν

/-- Ordered observation covariance on aperture coordinates and spin. -/
def Kernel.observationKernel (K : Kernel X Y) (μ : Measure X) (a b : Y) : ℂ :=
  ∫ x, K.amp x a * conj (K.amp x b) ∂μ

/-- Derives the actual full L² mode kernel of X†X from X,
including all cross-pocket blocks. -/
theorem Kernel.mode_product (K : Kernel X Y) (f : H2 μ) :
    ⇑((K.operator μ ν).adjoint (K.operator μ ν f)) =ᵐ[μ]
      (fun p => ∫ q, K.modeKernel ν p q * f q ∂μ) := by
  rw [K.operator_adjoint]
  filter_upwards [K.flip.operator_rep (K.operator μ ν f)] with p hp
  rw [hp, Kernel.form]
  change (∫ y, conj (K.amp p y) * K.operator μ ν f y ∂ν) = _
  calc
    _ = ∫ y, conj (K.amp p y) * K.form f y ∂ν :=
      integral_congr_ae ((K.operator_rep f).mono
        (fun y h => congrArg (conj (K.amp p y) * ·) h))
    _ = ∫ y, ∫ q, conj (K.amp p y) * K.amp q y * f q ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards with y
      rw [Kernel.form, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with q
      exact (mul_assoc ..).symm
    _ = ∫ q, ∫ y, conj (K.amp p y) * K.amp q y * f q ∂ν ∂μ := by
      apply integral_integral_swap
      have hf := (Lp.memLp f).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
      refine (((hf.norm.const_mul (K.cap*K.cap)).comp_snd ν).mono' ?_ ?_)
      · have h : Measurable (fun y => K.amp p y) :=
          (K.continuous.comp (continuous_const.prodMk continuous_id)).measurable
        exact (((Complex.continuous_conj.measurable.comp (h.comp measurable_fst)).mul
            (K.continuous.measurable.comp measurable_swap)).mul
          ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).aestronglyMeasurable
      · exact Eventually.of_forall fun z => by
          change ‖conj (K.amp p z.1) * K.amp z.2 z.1 * f z.2‖ ≤
            (K.cap*K.cap) * ‖f z.2‖
          simp only [norm_mul, Complex.norm_conj]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (K.norm_le p z.1) (K.norm_le z.2 z.1)
            (norm_nonneg _) K.cap_nonneg) (norm_nonneg _)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with q
      rw [Kernel.modeKernel, integral_mul_const]

/-- Derives the companion integrated spin-aperture kernel of XX†. -/
theorem Kernel.observation_product (K : Kernel X Y) (g : H2 ν) :
    ⇑(K.operator μ ν ((K.operator μ ν).adjoint g)) =ᵐ[ν]
      (fun a => ∫ b, K.observationKernel μ a b * g b ∂ν) := by
  have q := K.flip.mode_product (μ := ν) (ν := μ) g
  rw [← K.operator_adjoint, ContinuousLinearMap.adjoint_adjoint] at q
  simpa [Kernel.modeKernel, Kernel.observationKernel, Kernel.flip, Complex.conj_conj] using q

end C182TriadOp
