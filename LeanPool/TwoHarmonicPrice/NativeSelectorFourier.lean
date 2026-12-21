/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorPhysicalMarkov

/-! # Native Selector Fourier -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff

namespace C201.AppendixB.Selector.Common
open SpeedChange.OneSided _root_.C201.AppendixB.Selector.Cells
variable {ι : Type} [Fintype ι]
namespace Restart
open _root_.C201.AppendixB.Path
variable [Nonempty ι] (R : Recipe ι)

open Complex (I)
variable (θ : CellVector →L[ℝ] ℝ) (l : ℝ)

/-- Compensation of the genuine Gaussian characteristic function. -/
def osc (a : ℝ) (t : ℝ≥0) (x : Noise) :=
  Complex.exp (((x.1 t * a : ℝ) : ℂ) * I + ((t : ℝ) : ℂ) * a ^ 2 / 2)

theorem osc_mean (a : ℝ) (t : ℝ≥0) : (∫ x, osc a t x ∂W) = 1 := by
  have e := charFun_gaussianReal (μ := 0) (v := t) a
  rw [charFun_apply, ←
    (nativeScalarBrownianPathLaw_isPreBrownian.hasLaw_eval t).integral_comp
      (by fun_prop)] at e
  simp only [Function.comp_def, RCLike.inner_apply, conj_trivial, mul_comm a,
    Complex.ofReal_zero, mul_zero, zero_mul, zero_sub] at e
  simp only [osc, Complex.exp_add]
  unfold W
  rw [integral_mul_const, e, ← Complex.exp_add]
  convert Complex.exp_zero using 2
  ring

/-- The drift and Gaussian variance terms in one cell’s Fourier exponent. -/
def amount (i : ι) : ℂ :=
  (θ (R.J i) : ℂ) * I - ∑ j, (θ (R.σ i j) : ℂ) ^ 2 / 2
/-- The Fourier exponent integrated against the cell clocks and selector time. -/
def costClock (t : ℝ≥0) (z : SelectorState) : ℂ :=
  (∑ i, ((clock R t z i : ℝ) : ℂ) * amount R θ i) -
    ((t : ℝ) : ℂ) * (Real.sqrt (2 * R.γ) * l : ℝ) ^ 2 / 2
/-- The imaginary Fourier phase of a displacement on the covering space. -/
def wave (x : CoverPt) : ℂ :=
  ((θ x.1 + x.2 * l : ℝ) : ℂ) * I
/-- The exponential Fourier observable compensated by the integrated symbol. -/
def char (t : ℝ≥0) (x : World ι) :=
  Complex.exp (wave θ l (displacement R t x) - costClock R θ l t x.2.1)

theorem factor (t : ℝ≥0) (x : World ι) :
    char R θ l t x =
      osc (Real.sqrt (2 * R.γ) * l) t x.2.1.2 *
        ∏ i : ι × Fin 2, osc (θ (R.σ i.1 i.2)) (clock R t x.2.1 i.1) (x.2.2 i) := by
  unfold char osc
  rw [← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  have e :
    θ (displacement R t x).1 =
      ∑ i,
        ((clock R t x.2.1 i : ℝ) * θ (R.J i) +
          ∑ j, (x.2.2 (i, j)).1 (clock R t x.2.1 i) * θ (R.σ i j)) := by
    simp only [displacement, clockedDisplacement, _root_.map_sum, _root_.map_add,
      _root_.map_smul, smul_eq_mul]
    rfl
  have d : (displacement R t x).2 = Real.sqrt (2 * R.γ) * x.2.1.2.1 t := rfl
  unfold wave costClock amount
  rw [e, d, Fintype.sum_prod_type]
  push_cast
  simp only [add_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib, mul_sub,
    Finset.sum_sub_distrib]
  have a (i : ι) :
    ((clock R t x.2.1 i : ℝ) : ℂ) * θ (R.J i) * I =
      ((clock R t x.2.1 i : ℝ) : ℂ) * (θ (R.J i) * I) :=
    mul_assoc _ _ _
  simp only [a, mul_div_assoc']
  ring
end Restart
end C201.AppendixB.Selector.Common
