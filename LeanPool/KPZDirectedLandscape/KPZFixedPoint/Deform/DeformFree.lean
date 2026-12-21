/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Deform.RationalWeight
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The left part of the normalized circle and the replacement segments lie in
the disk `‖z‖ < 1`. A primitive there compares the integrals by their
endpoints, with the upper-to-lower orientation of the left circular arc.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- Outward direction on either of the two Airy rays. -/
noncomputable def deformRayDir (upper : Bool) : ℂ :=
  (1 : ℂ) / 2 + ((if upper then deformCircleRadius else -deformCircleRadius : ℝ) : ℂ) * Complex.I

theorem deformRayDir_norm (upper : Bool) : ‖deformRayDir upper‖ = 1 := by
  have hn := Complex.sq_norm (deformRayDir upper)
  have hc : Complex.normSq (deformRayDir upper) = 1 := by
    cases upper <;> simp [deformRayDir, Complex.normSq_apply] <;>
      nlinarith only [deformCircleRadius_sq]
  rw [hc] at hn
  nlinarith only [hn, norm_nonneg (deformRayDir upper)]

theorem deformRayDir_airyRay (upper : Bool) {u : ℝ} (hu : 0 ≤ u) :
    (u : ℂ) * deformRayDir upper = airyRay (if upper then u else -u) := by
  cases upper <;>
    simp [deformRayDir, airyRay, deformCircleRadius, abs_of_nonneg hu] <;>
    ring

/-- Integral of the weight along either outward ray, truncated at `T`. -/
noncomputable def deformRayIntegral (f : ℂ → ℂ) (upper : Bool) (T : ℝ) : ℂ :=
  ∫ u in 0..T, f ((u : ℂ) * deformRayDir upper) * deformRayDir upper

/-- The arc left after replacing the near part of the original circle. -/
noncomputable def deformFarIntegral (f : ℂ → ℂ) : ℂ :=
  ∫ θ in -deformCircleAngle..deformCircleAngle, deformCircleWeight f θ

private theorem deform_interval_primitive {f F : ℂ → ℂ} {g g' : ℝ → ℂ} {a b : ℝ}
    (hF : ∀ t ∈ uIcc a b, HasDerivAt F (f (g t)) (g t))
    (hg : ∀ t ∈ uIcc a b, HasDerivAt g (g' t) t)
    (hi : IntervalIntegrable (fun t => f (g t) * g' t) volume a b) :
    (∫ t in a..b, f (g t) * g' t) = F (g b) - F (g a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
  intro t ht
  change HasDerivAt (fun t : ℝ => F (g t)) (f (g t) * g' t) t
  simpa only [Function.comp_def, smul_apply, one_apply_eq_self, smul_eq_mul]
    using (hF t ht).complexToReal_fderiv.comp_hasDerivAt t (hg t ht)

theorem deform_circle_split (bar : Bool) (ε r : TASEP.Positive) (n : ℕ+) (y p : ℤ) :
    let f := deformWeight bar ε r n y p
    (∫ θ in 0..2 * Real.pi, deformCircleWeight f θ) =
      deformFarIntegral f + (deformRayIntegral f false (1 / 2) -
        deformRayIntegral f true (1 / 2)) := by
  let f := deformWeight bar ε r n y p
  let a := deformCircleAngle
  change (∫ θ in 0..2 * Real.pi, deformCircleWeight f θ) =
    deformFarIntegral f + (deformRayIntegral f false (1 / 2) - deformRayIntegral f true (1 / 2))
  have hd : DifferentiableOn ℂ f (Metric.ball 0 1) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    apply DifferentiableAt.differentiableWithinAt
    apply deformWeight_differentiableAt
    · intro he
      simp [he] at hz
    · intro he
      simp [he] at hz
  obtain ⟨F, hF⟩ := hd.isExactOn_ball
  have hnorm (upper : Bool) {t : ℝ} (ht : t ∈ uIcc 0 (1 / 2)) :
      (t : ℂ) * deformRayDir upper ∈ Metric.ball 0 1 := by
    rw [uIcc_of_le (by norm_num)] at ht
    rw [Metric.mem_ball, dist_zero_right, norm_mul, deformRayDir_norm, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2.trans_lt (by norm_num)
  have hray (upper : Bool) :
      deformRayIntegral f upper (1 / 2) =
        F (((1 / 2 : ℝ) : ℂ) * deformRayDir upper) - F 0 := by
    unfold deformRayIntegral
    conv_rhs => rw [← show ((0 : ℝ) : ℂ) * deformRayDir upper = 0 by simp]
    apply deform_interval_primitive
    · exact fun _ ht => hF _ (hnorm upper ht)
    · intro t _
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
        (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (deformRayDir upper)
    · apply ContinuousOn.intervalIntegrable
      refine ContinuousOn.mul ?_ continuousOn_const
      apply hd.continuousOn.comp (by fun_prop)
      exact fun _ ht => hnorm upper ht
  have hnear :
      (∫ θ in a..(2 * Real.pi - a), deformCircleWeight f θ) =
        F (airyRay (-1 / 2)) - F (airyRay (1 / 2)) := by
    have hend : circleMap 1 deformCircleRadius (2 * Real.pi - a) = airyRay (-1 / 2) := by
      rw [← deformCircle_endpoint_bottom]
      have hangle : 2 * Real.pi - a = -a + 2 * Real.pi := by ring
      rw [hangle]
      simp only [circleMap, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, add_mul,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, a]
    rw [← hend, ← deformCircle_endpoint_top]
    unfold deformCircleWeight
    apply deform_interval_primitive
    · intro θ hθ
      apply hF
      rw [uIcc_of_le (by dsimp only [a]; linarith [deformCircleAngle_lt_pi])] at hθ
      rw [Metric.mem_ball, dist_zero_right]
      exact (deformCircle_near_norm hθ).trans_lt (by norm_num)
    · exact fun θ _ => hasDerivAt_circleMap 1 deformCircleRadius θ
    · exact (deformCircleWeight_continuous bar ε r n y p).intervalIntegrable _ _
  have hperiod := (deformCircleWeight_periodic f).intervalIntegral_add_eq (-a) 0
  rw [zero_add, show -a + 2 * Real.pi = 2 * Real.pi - a by ring] at hperiod
  rw [← hperiod, ← intervalIntegral.integral_add_adjacent_intervals
    ((deformCircleWeight_continuous bar ε r n y p).intervalIntegrable (-a) a)
    ((deformCircleWeight_continuous bar ε r n y p).intervalIntegrable a (2 * Real.pi - a))]
  change deformFarIntegral f + _ = _
  rw [hnear, hray, hray, deformRayDir_airyRay false (by norm_num : (0 : ℝ) ≤ 1 / 2),
    deformRayDir_airyRay true (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [show -(1 / 2 : ℝ) = -1 / 2 by ring]
  abel

theorem deformFree_finite_contour (ε r : TASEP.Positive) (n : ℕ+) (y p : ℤ) :
    let f := deformWeight false ε r n y p
    (scaledDiscreteAiry false ε r n y p : ℂ) =
      (Real.sqrt ε.val : ℂ)⁻¹ *
        (deformRayIntegral f true (1 / 2) - deformRayIntegral f false (1 / 2) -
          deformFarIntegral f) / (2 * Real.pi * Complex.I) := by
  rw [scaledDiscreteAiry_eq_normalized_circle, deform_circle_split]
  ring

end KPZDirectedLandscape.KPZFixedPoint
