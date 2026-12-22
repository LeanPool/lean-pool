/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.ContinuousKernel

/-! # Strict positivity on the diagonal and propagation through intermediate points -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.FormData.IsDirichlet.EvaluationRows
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X]
  {μ : Measure X} [μ.IsOpenPosMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} (P : EvaluationRows h)
  {s t r : ℝ} {x y z : X}

omit [μ.IsOpenPosMeasure] in
theorem diagonal (nz : ∀ t > 0, ∀ x, P.row t x ≠ 0)
    (ht : 0 < t) (x : X) : 0 < P.kernel t x x := by
  rw [kernel,real_inner_self_eq_norm_sq]
  exact pow_pos (norm_pos_iff.mpr (nz _ (half_pos ht) x)) 2

theorem propagate (hs : 0 < s) (ht : 0 < t) (i : 0 < P.kernel s x z)
    (j : 0 < P.kernel t z y) : 0 < P.kernel (s+t) x y := by
  by_contra! k
  have l := le_antisymm k (P.nonneg (add_pos hs ht) x y)
  rw [P.ck hs ht] at l
  have b : Integrable (fun w => P.kernel s x w * P.kernel t w y) μ := by
    refine ((Lp.memLp (P.row s x)).integrable_mul (Lp.memLp (P.row t y))).congr ?_
    filter_upwards [P.row_rep hs x,P.row_rep ht y] with w hw he
    rw [Pi.mul_apply,hw,he,P.symm t y w]
  have a := (integral_eq_zero_iff_of_nonneg
    (fun w => mul_nonneg (P.nonneg hs x w) (P.nonneg ht w y)) b).mp l
  have h := Measure.eq_of_ae_eq a
    (((P.spatial hs).comp (continuous_const.prodMk continuous_id)).mul
      ((P.spatial ht).comp (continuous_id.prodMk continuous_const))) continuous_const
  exact (mul_pos i j).ne' (congrFun h z)

end
end LiYau.FormData.IsDirichlet.EvaluationRows

namespace LiYau.FormData.IsDirichlet.ContinuousRows
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X]
  {μ : Measure X} [μ.IsOpenPosMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} (P : ContinuousRows h)
  {s t r : ℝ} {x y z : X}

theorem zero_half (ht : 0 < t) (e : P.row t x = 0) : P.row (t/2) x = 0 := by
  have l (v : Lp ℝ 2 μ) : h.heat t v = 0 := by
    apply Lp.ext
    filter_upwards [P.rep _ ht v,Lp.coeFn_zero ℝ 2 μ] with y hy hz
    have j := P.uniform t ht y x
    rw [e,norm_zero] at j
    rw [hy,norm_eq_zero.mp j,inner_zero_right,hz]
    rfl
  have a (v : Lp ℝ 2 μ) : h.heat (t/2) v = 0 := by
    have g : ‖h.heat (t/2) v‖^2 = 0 := by
      rw [← real_inner_self_eq_norm_sq,← h.heat_symm (half_pos ht).le,
        ← h.heat_add (half_pos ht).le (half_pos ht).le,add_halves,l,inner_zero_left]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp g)
  have j := P.rep _ (half_pos ht) (P.row (t/2) x)
  rw [a] at j
  have k := Measure.eq_of_ae_eq ((Lp.coeFn_zero ℝ 2 μ).symm.trans j)
    continuous_const (continuous_const.inner (P.continuous _ (half_pos ht)))
  exact inner_self_eq_zero.mp (congrFun k x).symm

theorem row_ne [BorelSpace X] [ProperSpace X] [IsLocallyFiniteMeasure μ]
    (ht : 0 < t) (x : X) : P.row t x ≠ 0 := by
  intro e
  have z (n : ℕ) : P.row (t*(1/2)^n) x = 0 := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ,← mul_assoc,mul_one_div]
      exact P.zero_half (by positivity) ih
  let S := closedBall x 1
  let v : Lp ℝ 2 μ := indicatorConstLp 2 measurableSet_closedBall
    (isCompact_closedBall x 1).measure_lt_top.ne (1:ℝ)
  have j (n : ℕ) : h.heat (t*(1/2)^n) v = 0 := by
    have i : 0 < t*(1/2)^n := by positivity
    apply Lp.ext
    filter_upwards [P.rep _ i v,Lp.coeFn_zero ℝ 2 μ] with y hy hz
    have g := P.uniform _ i y x
    rw [z,norm_zero] at g
    rw [hy,norm_eq_zero.mp g,inner_zero_right,hz]
    rfl
  have L := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul t
  rw [mul_zero] at L
  have i := ((h.heat_continuous v).tendsto 0).comp L
  rw [h.heat_zero] at i
  have g : v = 0 := tendsto_nhds_unique_of_eventuallyEq i tendsto_const_nhds
    (Eventually.of_forall j)
  have b : ⇑v =ᵐ[μ] S.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  rw [g] at b
  have H : μ S = 0 := measure_mono_null (fun y hy =>
    show ¬(0 : X → ℝ) y = S.indicator (fun _ => (1:ℝ)) y by simp [hy])
    (ae_iff.mp ((Lp.coeFn_zero ℝ 2 μ).symm.trans b))
  exact (measure_closedBall_pos μ x one_pos).ne' H

theorem diagonal [BorelSpace X] [ProperSpace X] [IsLocallyFiniteMeasure μ]
    (ht : 0 < t) (x : X) : 0 < P.kernel t x x := by
  exact P.evaluation.diagonal (fun _ h => P.row_ne h) ht x

theorem propagate (hs : 0 < s) (ht : 0 < t) (i : 0 < P.kernel s x z)
    (j : 0 < P.kernel t z y) : 0 < P.kernel (s+t) x y :=
  P.evaluation.propagate hs ht i j

end
end LiYau.FormData.IsDirichlet.ContinuousRows
