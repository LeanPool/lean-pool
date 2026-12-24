/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.HaarSwap
public import LeanPool.LiYau.Nash.GradientL1

/-! # Inversion costs at most an exponential distance weight -/

@[expose] public section

open Filter MeasureTheory Metric Set Real
namespace LiYau
open FormData.IsDirichlet ShortTimeKernel
variable {X : Type*} [MetricSpace X] [Group X] [IsTopologicalGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [GeodesicSpace X]
  [IsIsometricSMul X X] {μ : Measure X} [μ.IsMulLeftInvariant] [SigmaFinite μ]
  {c r R : ℝ}

/-- The exponential weight controlling the effect of distance in the group comparison. -/
noncomputable def distortion (c r : ℝ) (x : X) := exp (4*log c * (dist x 1/r))

omit [IsTopologicalGroup X] [μ.IsMulLeftInvariant] [SigmaFinite μ] in
theorem right_ball_growth (hc : 1 ≤ c) (Dbl : VolumeBound μ R c) (hr : 0 < r)
    (j : r ≤ R) (z : X) :
    μ ((fun y => y*z) ⁻¹' ball 1 r) ≤
      ENNReal.ofReal (growthCost c * distortion c r z) * μ (ball 1 r) := by
  have i : (fun y => y*z) ⁻¹' ball 1 r ⊆ ball 1 (r+dist z 1) := by
    intro x hx
    have e := dist_mul_left x z 1
    rw [mul_one,dist_comm (x*z) x] at e
    change x*z ∈ ball 1 r at hx
    rw [mem_ball]
    linarith [mem_ball.mp hx,dist_triangle x (x*z) 1]
  have q := rev_vol1 μ geo_step hc Dbl 1 hr j
    (show 0 ≤ r + dist z 1 by positivity)
  unfold growthCost distortion
  rw [mul_assoc,← exp_add,show 4*log c+4*log c*(dist z 1/r) =
    4*log c*((r+dist z 1)/r) by field_simp]
  exact (measure_mono i).trans q

theorem inversion_integral (hc : 1 ≤ c) (Dbl : VolumeBound μ R c) (hr : 0 < r)
    (j : r ≤ R) (k : μ (ball 1 r) < ⊤) (p : 0 < μ (ball 1 r))
    {f : X → ℝ} (i : Measurable f) (n : ∀ x, 0 ≤ f x)
    (u : Integrable (fun x => distortion c r x * f x) μ) :
    Integrable (fun x => f x⁻¹) μ ∧ (∫ x, f x⁻¹ ∂μ) ≤
      growthCost c * ∫ x, distortion c r x * f x ∂μ := by
  have g : 0 ≤ growthCost c := by unfold growthCost;positivity
  have b : (∫⁻ x, ENNReal.ofReal (f x⁻¹) ∂μ) ≤
      ENNReal.ofReal (growthCost c * ∫ x, distortion c r x * f x ∂μ) := by
    apply (ENNReal.mul_le_mul_iff_left p.ne' k.ne).mp
    rw [← haar_swap i.ennreal_ofReal,ENNReal.ofReal_mul g,
      ofReal_integral_eq_lintegral_ofReal u
        (Eventually.of_forall fun x => mul_nonneg (exp_pos _).le (n x)),
      ← lintegral_const_mul _ (by unfold distortion; fun_prop),
      ← lintegral_mul_const _ (by unfold distortion; fun_prop)]
    apply lintegral_mono
    intro x
    refine (mul_le_mul_of_nonneg_left (right_ball_growth hc Dbl hr j x) zero_le).trans_eq ?_
    dsimp only
    rw [ENNReal.ofReal_mul g,ENNReal.ofReal_mul (show 0 ≤ distortion c r x from (exp_pos _).le)]
    ac_rfl
  have y : Integrable (fun x => f x⁻¹) μ := by
    refine ⟨(i.comp measurable_inv).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => n x⁻¹)]
    exact b.trans_lt ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal y (Eventually.of_forall fun x => n x⁻¹)] at b
  exact ⟨y,(ENNReal.ofReal_le_ofReal_iff (mul_nonneg g (integral_nonneg fun x =>
    mul_nonneg (exp_pos _).le (n x)))).mp b⟩

end LiYau
