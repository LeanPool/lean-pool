/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSmoothConvolution

/-! # Native Smooth Operator -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff ComplexConjugate

namespace C201.AppendixB.Selector.Common.Restart
open _root_.C201.AppendixB.Selector.Cells

namespace Smooth

variable {ι : Type} [Fintype ι] [Nonempty ι] (R : Recipe ι) (g : Func)

theorem expand (f : CoverPt → ℂ) (x : CoverPt) :
    operator R f x =
      (∑ i, ∑ j, (R.M (projectPt x) i j : ℂ) * partialC i (partialC j f) x) +
        ∑ j, (R.v (projectPt x) j : ℂ) * partialC j f x := by
  rw [operator, ← R.lift_M, ← R.lift_v]
  congr 1
  simp only [partialC, flat, deriv_const_mul_field, Finset.mul_sum, Complex.ofReal_mul,
    ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (R.S.density_pos x).ne'),
    one_mul]

/-- Combines shifted first and second derivatives with drift and mobility at the base point. -/
def unshifted (z : Pt) : Space :=
  (∑ i, ∑ j, (R.M z i j : ℂ) • ((g.d j).d i).shift z) + ∑ j, (R.v z j : ℂ) • (g.d j).shift z

theorem cont_op : Continuous (unshifted R g) := by
  apply proj_quot.continuous_iff.mpr
  simp only [Function.comp_def, unshifted, ← R.lift_M, ← R.lift_v]
  exact
    (continuous_finsetSum _ fun i _ =>
          continuous_finsetSum _ fun j _ =>
            (Complex.continuous_ofReal.comp (R.S.mobility_smooth i j).continuous).smul
              (((g.d j).d i).shift_c.comp proj_quot.continuous)).add
      (continuous_finsetSum _ fun j _ =>
        (Complex.continuous_ofReal.comp
              ((continuous_apply j).comp R.S.current_smooth.continuous)).smul
          ((g.d j).shift_c.comp proj_quot.continuous))

theorem zero_op (x : CoverPt) : unshifted R g (projectPt x) 0 = operator R g.f x := by
  simp only [expand, unshifted, ContinuousMap.add_apply, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul, Func.shift, ContinuousMap.coe_mk, sub_zero,
    Func.read]
  rfl

theorem conv_op {χ : Space} {θ : CellVector →L[ℝ] ℝ} {l : ℝ}
    (e : ∀ x, χ (projectPt x) = test θ l 0 x) (x : CoverPt) :
    coeff χ (unshifted R g (projectPt x)) = g.cval χ 0 * operator R (test θ l 0) x := by
  have dd (i j : Axis) :
    partialC i (partialC j (test θ l 0)) x =
      test θ l 0 x * (freq θ l i * Complex.I) * (freq θ l j * Complex.I) := by
    rw [funext (fun z => partial_test θ l 0 z j)]
    exact ((diff_test θ l 0 x i).mul_const ((freq θ l j : ℂ) * Complex.I)).deriv
  have dj (j : Axis) := congrFun (g.coeff_d_wave e j) x
  simp only [unshifted, _root_.map_add, _root_.map_sum, _root_.map_smul, smul_eq_mul,
    show ∀ (a : Func) z, coeff χ (a.shift z) = a.cval χ z from fun _ _ => rfl, expand, dd,
    partial_test, Func.coeff_dd_wave g e, mul_add, Finset.mul_sum]
  simp only [Function.comp_apply] at dj
  simp_rw [dj]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Smooth
end C201.AppendixB.Selector.Common.Restart
