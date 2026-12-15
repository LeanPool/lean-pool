/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Density.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Algebra.Support
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-! The distributional second derivative of the lagged minimum. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

private theorem density_abs_min_le (a b : ℝ) : |min a b| ≤ |a| + |b| := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · rw [min_eq_right h]
    exact le_add_of_nonneg_left (abs_nonneg _)

/-- Product integrability for a lagged minimum against a weight with an integrable first moment. -/
theorem integrable_minLag_mul_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {UA UB : Ω → ℝ}
    (hA : Integrable UA P) (hB : Integrable UB P) (c : ℝ) {w : ℝ → ℝ}
    (hw : Integrable w ν) (hw₁ : Integrable (fun y => y * w y) ν) :
    Integrable (fun z : Ω × ℝ => min (UA z.1) (UB z.1 + (c + z.2)) * w z.2) (P.prod ν) := by
  have hb : Integrable (fun ω => |UA ω| + |UB ω| + |c|) P :=
    (hA.abs.add hB.abs).add (integrable_const _)
  have hi := (hb.mul_prod hw.abs).add
    ((integrable_const (μ := P) (1 : ℝ)).mul_prod hw₁.abs)
  refine hi.mono' ?_ (ae_of_all _ fun ⟨ω, y⟩ => ?_)
  · exact (((hA.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).min
      ((hB.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).add
        (aemeasurable_const.add measurable_snd.aemeasurable))).mul
      (hw.aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).aestronglyMeasurable
  · change ‖min (UA ω) (UB ω + (c + y)) * w y‖ ≤
      (|UA ω| + |UB ω| + |c|) * |w y| + 1 * |y * w y|
    rw [Real.norm_eq_abs, abs_mul, abs_mul, one_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right ((density_abs_min_le _ _).trans ?_) (abs_nonneg _)
    linarith only [abs_add_le (UB ω) (c + y), abs_add_le c y]

private theorem density_min_test_pointwise (a b : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∫ c, min a (b + c) * iteratedDeriv 2 φ c = -φ (a - b) := by
  let d := a - b
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hder : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv.mp hφ).2.2
  have hs : HasCompactSupport (deriv φ) := hc.deriv
  have hss : HasCompactSupport (deriv (deriv φ)) := hs.deriv
  have hcont : Continuous (deriv (deriv φ)) := hder.continuous_deriv le_rfl
  have hmin : Continuous (fun x => min a (b + x) * deriv (deriv φ) x) := by fun_prop
  have hi : Integrable (fun x => min a (b + x) * deriv (deriv φ) x) :=
    hmin.integrable_of_hasCompactSupport (hss.mul_left (f := fun x => min a (b + x)))
  let F : ℝ → ℝ := fun x => (b + x) * deriv φ x - φ x
  have hFc : HasCompactSupport F := (hs.mul_left (f := fun x => b + x)).sub hc
  have hFD (x : ℝ) : HasDerivAt F ((b + x) * deriv (deriv φ) x) x := by
    have hD := (hder.differentiable one_ne_zero x).hasDerivAt
    have hD₀ := (hφ₁.differentiable one_ne_zero x).hasDerivAt
    convert (((hasDerivAt_id x).const_add b).mul hD).sub hD₀ using 1
    · rfl
    · dsimp only [id]
      ring
  have hF : ContDiff ℝ 1 F := by dsimp [F]; fun_prop
  have hleft := hFc.integral_Iic_deriv_eq hF d
  simp_rw [fun x => (hFD x).deriv] at hleft
  have hright := hs.integral_Ioi_deriv_eq hder d
  have hsplit := integral_add_compl (s := Iic d) measurableSet_Iic hi
  rw [compl_Iic] at hsplit
  rw [show iteratedDeriv 2 φ = deriv (deriv φ) by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one],
    ← hsplit]
  have hl : ∫ x in Iic d, min a (b + x) * deriv (deriv φ) x =
      ∫ x in Iic d, (b + x) * deriv (deriv φ) x := by
    apply setIntegral_congr_fun measurableSet_Iic
    intro x hx
    change min a (b + x) * _ = _
    rw [min_eq_right (show b + x ≤ a by have h : x ≤ a - b := hx; linarith only [h])]
  have hr : ∫ x in Ioi d, min a (b + x) * deriv (deriv φ) x =
      ∫ x in Ioi d, a * deriv (deriv φ) x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change min a (b + x) * _ = _
    rw [min_eq_left (show a ≤ b + x by have h : a - b < x := hx; linarith only [h])]
  rw [hl, hr, hleft, integral_const_mul, hright]
  dsimp [F, d]
  ring

theorem integral_minLagMean_mul_iteratedDeriv_two {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (UA UB : Ω → ℝ) (hA : Integrable UA P)
    (hB : Integrable UB P) (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ c, minLagMean P UA UB c * iteratedDeriv 2 φ c =
      -∫ ω, φ (UA ω - UB ω) ∂P := by
  let w := iteratedDeriv 2 φ
  have hwc : Continuous w := hφ.continuous_iteratedDeriv 2 (by norm_num)
  have hws : HasCompactSupport w := by
    dsimp only [w]
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    exact hφc.deriv.deriv
  have hw : Integrable w := hwc.integrable_of_hasCompactSupport hws
  have hw₁ : Integrable (fun y => y * w y) :=
    (continuous_id.mul hwc).integrable_of_hasCompactSupport (hws.mul_left (f := id))
  have hi : Integrable (Function.uncurry (fun ω c => min (UA ω) (UB ω + c) * w c))
      (P.prod volume) := by
    change Integrable (fun z : Ω × ℝ => min (UA z.1) (UB z.1 + z.2) * w z.2) _
    simpa only [zero_add] using integrable_minLag_mul_prod hA hB 0 hw hw₁
  calc
    _ = ∫ c, ∫ ω, min (UA ω) (UB ω + c) * w c ∂P := by
      simp only [minLagMean, integral_mul_const, w]
    _ = ∫ ω, (∫ c, min (UA ω) (UB ω + c) * w c) ∂P :=
      (integral_integral_swap hi).symm
    _ = _ := by
      simp only [w, density_min_test_pointwise _ _ hφ hφc, integral_neg]

end FPPCurvature
