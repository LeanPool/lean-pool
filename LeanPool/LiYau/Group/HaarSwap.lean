/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.Modular

/-! # Change of variables for inversion using the volumes of right translates -/

@[expose] public section

open MeasureTheory Metric Set
namespace LiYau
variable {X : Type*} [MetricSpace X] [Group X] [IsTopologicalGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [μ.IsMulLeftInvariant] [SigmaFinite μ]
  {r : ℝ} {f : X → ENNReal}

theorem haar_swap (i : Measurable f) (r : ℝ) :
    (∫⁻ z, f z * μ ((fun y => y*z) ⁻¹' ball 1 r) ∂μ) =
      (∫⁻ y, f y⁻¹ ∂μ) * μ (ball 1 r) := by
  let g := (ball (1:X) r).indicator (fun _ => (1 : ENNReal))
  have m : Measurable g := measurable_const.indicator measurableSet_ball
  have e (z : X) : f z * μ ((fun y => y*z) ⁻¹' ball 1 r) =
      ∫⁻ y, f z * g (y*z) ∂μ := by
    rw [lintegral_const_mul _ (by fun_prop)]
    have a : (fun y => g (y*z)) =
        ((fun y => y*z) ⁻¹' ball 1 r).indicator (fun _ => (1:ENNReal)) := by
      ext y
      by_cases h : y*z ∈ ball 1 r <;> simp [g,h]
    rw [a,lintegral_indicator (measurableSet_ball.preimage (by fun_prop)),
      setLIntegral_const,one_mul]
  have b (y : X) : (∫⁻ z, f z * g (y*z) ∂μ) = ∫⁻ z, f (y⁻¹*z) * g z ∂μ := by
    rw [← lintegral_mul_left_eq_self (μ:=μ) (fun z => f z * g (y*z)) y⁻¹]
    simp only [mul_inv_cancel_left]
  have a (z : X) : (∫⁻ y, f (y⁻¹*z) * g z ∂μ) = (∫⁻ y, f y⁻¹ ∂μ)*g z := by
    rw [lintegral_mul_const _ (by fun_prop),
      ← lintegral_mul_left_eq_self (μ:=μ) (fun y => f (y⁻¹*z)) z]
    simp
  simp_rw [e]
  rw [lintegral_lintegral_swap (by fun_prop)]
  simp_rw [b]
  rw [lintegral_lintegral_swap (by fun_prop)]
  simp_rw [a]
  rw [lintegral_const_mul _ m]
  simp [g,lintegral_indicator measurableSet_ball]

end LiYau
