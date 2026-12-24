/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.OU.Operator

/-! # The Mehler integral solves the classical OU equation -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ContDiff
namespace LiYau.OU
noncomputable section

theorem param {F G : ℝ → ℝ → ℝ} {x : ℝ} {J : Set ℝ} (o : IsOpen J) (i : x ∈ J)
    (c : ∀ r ∈ J, Continuous (F r))
    (d : ∀ r ∈ J, ∀ y, ContinuousAt G.uncurry (r, y))
    (e : ∀ r ∈ J, ∀ y, HasDerivAt (fun z => F z y) (G r y) r)
    {f : ℝ → ℝ} (b : Continuous f) (k : HasCompactSupport f) :
    HasDerivAt (fun z => ∫ y, F z y * f y ∂γ) (∫ y, G x y * f y ∂γ) x := by
  obtain ⟨ε,p,l⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds i)
  have D : ContinuousOn G.uncurry (Metric.closedBall x ε ×ˢ tsupport f) :=
    fun z hz => (d _ (l hz.1) _).continuousWithinAt
  obtain ⟨C,m⟩ := ((isCompact_closedBall _ _).prod k.isCompact).exists_bound_of_continuousOn D
  have B : Continuous (G x) := continuous_iff_continuousAt.mpr fun y =>
    (d x i y).comp (continuousAt_const.prodMk_nhds continuousAt_id)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun r y => F r y * f y) (F':=fun r y => G r y * f y)
    (bound:=fun y => C * ‖f y‖) (Metric.closedBall_mem_nhds x p)
    ((o.eventually_mem i).mono fun r hr => ((c r hr).mul b).aestronglyMeasurable)
    (((c _ i).mul b).integrable_of_hasCompactSupport k.mul_left)
    (B.mul b).aestronglyMeasurable ?_ ((b.integrable_of_hasCompactSupport k).norm.const_mul _)
    (ae_of_all _ fun y r hr => (e r (l hr) y).mul_const _)).2
  filter_upwards with y r hr
  by_cases h : y ∈ tsupport f
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (m (r,y) ⟨hr,h⟩) (norm_nonneg _)
  simp [image_eq_zero_of_notMem_tsupport h]

theorem kernel_time {t : ℝ} (h : 0 < t) (x y : ℝ) :
    HasDerivAt (fun r => kernel r x y) (kernel t x y * rate t x y) t := by
  simpa only [kernel,log_exp] using (time_deriv h x y).exp

theorem grad_deriv {t : ℝ} (h : 0 < t) (x y : ℝ) :
    HasDerivAt (fun z => gradK t z y) (kernel t x y * rate t x y + x * gradK t x y) x := by
  have S : HasDerivAt (fun z => slope t z y) (-(a t)^2/v t) x := by
    convert ((((hasDerivAt_id' x).const_mul (a t)).const_sub y).const_mul (a t)).div_const (v t)
      using 1
    · rfl
    ring
  apply ((kernel_deriv h x y).mul S).congr_deriv
  unfold gradK slope rate
  have := v_pos h
  field_simp
  ring

theorem pde {t : ℝ} (h : 0 < t) {f : ℝ → ℝ} (c : Continuous f) (k : HasCompactSupport f) (x : ℝ) :
    HasDerivAt (fun r => P r f x) (generator (P t f) x) t := by
  have C : Continuous (fun y => kernel t x y * rate t x y) := by
    unfold kernel logK rate;fun_prop
  have T := param (F:=fun r => kernel r x) (G:=fun r y => kernel r x y * rate r x y)
    isOpen_Ioi (show t ∈ Ioi (0:ℝ) from h) (fun r _ => kernel_cont _ _) (by
      intro r hr y
      have W : 0 < v r := v_pos hr
      have N : v r ≠ 0 := W.ne'
      have A : ContinuousAt (fun z : ℝ × ℝ => a z.1) (r,y) := by unfold a;fun_prop
      have V : ContinuousAt (fun z : ℝ × ℝ => v z.1) (r,y) := by unfold v a;fun_prop
      have Y : ContinuousAt (fun z : ℝ × ℝ => z.2) (r,y) := continuousAt_snd
      have Z := Y.sub (A.mul_const x)
      have L := (((V.log N).neg.div_const 2).add ((Y.pow 2).div_const 2)).sub
        ((Z.pow 2).div (V.const_mul 2) (mul_ne_zero (by norm_num) N))
      exact (Real.continuous_exp.continuousAt.comp L).mul ((((A.pow 2).neg.div V N).sub
        (((Z.mul A).mul_const x).div V N)).add
        (((Z.pow 2).mul (A.pow 2)).div (V.pow 2) (pow_ne_zero 2 N))))
    (fun r hr => kernel_time hr x) c k
  have E := param (F:=gradK t) (G:=fun z y => kernel t z y * rate t z y + z * gradK t z y)
    isOpen_univ (mem_univ x) (fun z _ => grad_cont _ _) (by
      intro z _ y
      unfold Function.uncurry gradK kernel logK rate slope
      fun_prop) (fun z _ => grad_deriv h z) c k
  have Y : deriv (P t f) = fun z => ∫ y, gradK t z y * f y ∂γ :=
    funext fun z => (differentiate h z (c.integrable_of_hasCompactSupport k)).2.deriv
  apply T.congr_deriv
  rw [generator,Y,E.deriv]
  simp only [add_mul,mul_assoc x]
  have I : Integrable (fun y => kernel t x y * rate t x y * f y) γ :=
    (C.mul c).integrable_of_hasCompactSupport k.mul_left
  have J : Integrable (fun y => gradK t x y * f y) γ :=
    ((grad_cont t x).mul c).integrable_of_hasCompactSupport k.mul_left
  rw [integral_add I (J.const_mul x),
    integral_const_mul,add_sub_cancel_right]
end
end LiYau.OU
