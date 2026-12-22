/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.BumpIteration

/-! # Radial tents bounding small closed-ball averages -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [Group X]
  [IsTopologicalGroup X] [SecondCountableTopology X] [BorelSpace X]
  {μ : Measure X} [μ.IsMulLeftInvariant]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ}
  {t r s c R M N : ℝ} {a b : F} {f g : X → ℝ}
variable [SigmaFinite μ] [μ.IsOpenPosMeasure] [IsIsometricSMul X X]
  {v : Lp ℝ 2 μ} (Z : LeftForm D)
variable [LocallyCompactSpace X] [μ.Regular] (d : h.EnergyDominant)
  (m : h.Intrinsic d) [CompleteSpace X]
open Kernel

omit [SecondCountableTopology X] [SigmaFinite μ] [IsTopologicalGroup X] [CompleteSpace X]
    [μ.IsMulLeftInvariant] [LocallyCompactSpace X] in
theorem tent_exists [ProperSpace X] (hr : 0 < r) :
    ∃ v : Lp ℝ 2 μ, UnitBump v ∧
      ∀ᵐ x ∂μ, x ∈ closedBall (1:X) r → (2*μ.real (ball 1 (2*r)))⁻¹ ≤ v x := by
  let T := ball (1:X) (2*r)
  let A := (2*μ.real T)⁻¹
  have k : μ T < ⊤ := measure_ball_lt_top
  have p : 0 < μ.real T := ENNReal.toReal_pos (measure_ball_pos μ 1 (by positivity)).ne' k.ne
  have a : 0 < A := by unfold A; positivity
  let f := fun x : X => A * max 0 (2 - dist x 1 / r)
  have c : Continuous f := by unfold f;fun_prop
  have e (x : X) (hx : x ∉ T) : f x = 0 := by
    have j : 2*r ≤ dist x 1 := le_of_not_gt hx
    unfold f
    rw [max_eq_left (sub_nonpos.mpr ((le_div_iff₀ hr).mpr j)),mul_zero]
  have s : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (1:X) (2*r))
    exact fun x hx => ball_subset_closedBall (by_contra fun h => hx (e x h))
  have i : MemLp f 2 μ := c.memLp_of_hasCompactSupport s
  let v := i.toLp _
  have h : ⇑v =ᵐ[μ] f := i.coeFn_toLp
  have l (x) : f x ≤ A*2 := mul_le_mul_of_nonneg_left
    (max_le (by norm_num) (sub_le_self _ (by positivity))) a.le
  have j := c.integrable_of_hasCompactSupport (μ:=μ) s
  refine ⟨v,⟨j.congr h.symm,?_,?_,⟨A*2,by positivity,?_⟩,f,h,A/r,by positivity,?_⟩,?_⟩
  · rw [integral_congr_ae h,← setIntegral_eq_integral_of_forall_compl_eq_zero e]
    refine (integral_mono j.integrableOn (integrableOn_const k.ne) l).trans_eq ?_
    rw [setIntegral_const,smul_eq_mul]
    unfold A
    field_simp
  · filter_upwards [h] with x hx
    rw [hx];unfold f;positivity
  · filter_upwards [h] with x hx
    rw [hx];exact l _
  · intro x y
    have z (x : X) : dist x 1 = dist x⁻¹ 1 := by
      simpa [dist_comm] using (dist_mul_left x⁻¹ x 1).symm
    unfold f
    rw [← mul_sub,abs_mul,abs_of_pos a,div_mul_eq_mul_div, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ a.le
    rw [max_comm 0,max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left,← sub_div,abs_div,abs_of_pos hr,z x,z y,dist_comm x⁻¹ y⁻¹]
    exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ _) hr.le
  filter_upwards [h] with x hx h'
  rw [hx]
  exact le_mul_of_one_le_right a.le (le_max_of_le_right (by
    linarith [(div_le_one hr).mpr (mem_closedBall.mp h')]))

end
end LiYau.FormData.IsDirichlet
