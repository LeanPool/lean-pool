/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.C182DirectionalRank.C182TriadOp.HilbertSchmidt
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.Basic

/-! # Eq14 Physical Kernel Exact HS Energy -/

public section
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap C182TriadOp
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace C181Broader

private theorem eq14_norm_sq_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X} (v : H2 μ) :
    ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner v v)]
  apply integral_congr_ae
  filter_upwards with x
  rw [inner_self_eq_norm_sq_to_K]
  change ((Complex.ofReal ‖v x‖)^2).re = ‖v x‖^2
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- Parseval for the actual input feature of the integral operator,
retaining the squared-amplitude form used in the physical trace. -/
theorem eq14_kernel_input_feature_parseval {X Y I : Type*} [TopologicalSpace X] [TopologicalSpace
  Y]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (K : Kernel X Y) (b : HilbertBasis I ℂ (H2 μ)) (y : Y) :
    HasSum (fun i => ‖K.form (b i) y‖^2) (∫ x, ‖K.amp x y‖^2 ∂μ) := by
  let v := K.inputFeature μ y
  have h := (b.hasSum_inner_mul_inner v v).mapL Complex.reCLM
  change HasSum (fun i => (inner ℂ v (b i) * inner ℂ (b i) v).re) (inner ℂ v v).re at h
  have hr : (inner ℂ v v).re = ‖v‖^2 := by
    rw [inner_self_eq_norm_sq_to_K]
    change ((Complex.ofReal ‖v‖)^2).re = ‖v‖^2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hr] at h
  change HasSum _ (‖K.inputFeature μ y‖ ^ 2) at h
  rw [K.inputFeature_energy] at h
  refine h.congr_fun (fun i => ?_)
  have hx : inner ℂ (b i) v = conj (inner ℂ v (b i)) := (inner_conj_symm (b i) v).symm
  rw [hx, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, K.inputFeature_inner]

/-- Exact Hilbert-Schmidt energy on a complete countable basis of the
original measured kernel operator. This is equality, rather than the
earlier finite Bessel inequality, and still uses the same physical measures. -/
theorem eq14_kernel_basis_energy_exact {X Y I : Type*} [Countable I]
    [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] [SecondCountableTopology Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (K : Kernel X Y) (b : HilbertBasis I ℂ (H2 μ)) :
    (∑' i, ‖K.operator μ ν (b i)‖^2) = ∫ y, ∫ x, ‖K.amp x y‖^2 ∂μ ∂ν := by
  have hRep (i : I) :
      (fun y => ‖K.operator μ ν (b i) y‖^2) =ᵐ[ν] (fun y => ‖K.form (b i) y‖^2) :=
    (K.operator_rep (ν := ν) (b i)).mono (fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h)
  have hI (i : I) : Integrable (fun y => ‖K.form (b i) y‖^2) ν :=
    ((Lp.memLp (K.operator μ ν (b i))).integrable_norm_pow (p := 2) (by decide)).congr (hRep i)
  have hEnergy (i : I) : ‖K.operator μ ν (b i)‖^2 = ∫ y, ‖K.form (b i) y‖^2 ∂ν :=
    (eq14_norm_sq_L2 (K.operator μ ν (b i))).trans (integral_congr_ae (hRep i))
  have hS : Summable (fun i => ∫ y, ‖‖K.form (b i) y‖^2‖ ∂ν) :=
    (K.summable_HS_energy (μ := μ) (ν := ν) b b.orthonormal).congr fun i =>
      (hEnergy i).trans (integral_congr_ae (Eventually.of_forall fun y =>
        (Real.norm_of_nonneg (sq_nonneg ‖K.form (b i) y‖)).symm))
  calc
    _ = ∑' i, ∫ y, ‖K.form (b i) y‖^2 ∂ν := tsum_congr hEnergy
    _ = ∫ y, ∑' i, ‖K.form (b i) y‖^2 ∂ν := integral_tsum_of_summable_integral_norm hI hS
    _ = _ := integral_congr_ae (Eventually.of_forall fun y => (eq14_kernel_input_feature_parseval
      K b y).tsum_eq)

end C181Broader
