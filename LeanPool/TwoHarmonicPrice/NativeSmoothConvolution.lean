/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import LeanPool.TwoHarmonicPrice.NativeSmoothPartial

/-! # Native Smooth Convolution -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff ComplexConjugate

namespace C201.AppendixB.Selector.Common.Restart
open _root_.C201.AppendixB.Selector.Cells

namespace Smooth

namespace Func
variable (g : Func) (χ : Space)
/-- Integrates a mode against the smooth function evaluated at the shift minus the argument. -/
def cval (q : Pt) :=
  coeff χ (g.shift q)
theorem coeff_scale (h : χ ∈ modes) (z : Pt) : g.cval χ z = g.cval χ 0 * χ z := by
  unfold cval
  rw [coeff_apply, coeff_apply, ← integral_mul_const, ←
    integral_add_right_eq_self (fun q => χ q * g.shift z q) z]
  apply integral_congr_ae
  exact
    ae_of_all _ fun q => by
      simp [shift, char_add h]
      ring

theorem coeff_d (i : Axis) (x : CoverPt) :
    (g.d i).cval χ (projectPt x) = partialC i (g.cval χ ∘ projectPt) x := by
  let F (t : ℝ) (y : Pt) := χ y * g.shift (projectPt (x + t • basis i)) y
  let G (t : ℝ) (y : Pt) := χ y * (g.d i).shift (projectPt (x + t • basis i)) y
  have h :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := G) (x₀ :=
      (0 : ℝ)) (bound := fun _ => ‖χ‖ * ‖(g.d i).down‖) univ_mem
      (Eventually.of_forall fun t =>
        (χ.continuous.mul (g.shift _).continuous).aestronglyMeasurable)
      (int (χ.continuous.mul (g.shift _).continuous))
      (χ.continuous.mul ((g.d i).shift _).continuous).aestronglyMeasurable
      (ae_of_all _ fun y t _ =>
        (norm_mul _ _).trans_le
          (mul_le_mul (χ.norm_coe_le_norm y) ((g.d i).down.norm_coe_le_norm _) (norm_nonneg _)
            (norm_nonneg _)))
      (integrable_const _) (ae_of_all _ fun y t _ => (g.shift_d x y i t).const_mul (χ y))
  simpa only [partialC, Function.comp_def, cval, coeff_apply, G, F, zero_smul, add_zero] using
    h.2.deriv.symm

variable {χ} {θ : CellVector →L[ℝ] ℝ} {l : ℝ}
theorem coeff_wave (e : ∀ x, χ (projectPt x) = test θ l 0 x) :
    g.cval χ ∘ projectPt = fun x => g.cval χ 0 * test θ l 0 x := by
  exact funext fun x => (g.coeff_scale χ ⟨θ, l, e⟩ _).trans (congrArg _ (e x))

theorem coeff_d_wave (e : ∀ x, χ (projectPt x) = test θ l 0 x) (i : Axis) :
    (g.d i).cval χ ∘ projectPt = fun x =>
      g.cval χ 0 * (test θ l 0 x * (freq θ l i * Complex.I)) := by
  funext x
  rw [Function.comp_apply, coeff_d, g.coeff_wave e]
  exact ((diff_test θ l 0 x i).const_mul (g.cval χ 0)).deriv

theorem coeff_dd_wave (e : ∀ x, χ (projectPt x) = test θ l 0 x) (i j : Axis) (x : CoverPt) :
    ((g.d j).d i).cval χ (projectPt x) =
      g.cval χ 0 * (test θ l 0 x * (freq θ l i * Complex.I) * (freq θ l j * Complex.I)) := by
  rw [coeff_d, g.coeff_d_wave e]
  exact
    (((diff_test θ l 0 x i).mul_const (freq θ l j * Complex.I)).const_mul (g.cval χ 0)).deriv
end Func

end Smooth
end C201.AppendixB.Selector.Common.Restart
