/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.OU.Operator

/-! # Spatial regularity and time zero for smooth compact data -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ContDiff
namespace LiYau.OU
noncomputable section

theorem standard {t : ℝ} (h : 0 < t) (x : ℝ) {f : ℝ → ℝ} (m : Measurable f) :
    P t f x = ∫ y, f (a t*x+√(v t)*y) ∂γ := by
  have E : NNReal.mk ((√(v t))^2) (sq_nonneg _) = variance t := by
    ext;exact (sq_sqrt (v_pos h).le).trans (coe_var h).symm
  rw [translate h x m,← integral_map (φ:=fun y => √(v t)*y)
    (f := fun y => f (a t * x + y)) (by fun_prop)
    (m.comp (measurable_const.add measurable_id)).aestronglyMeasurable]
  unfold γ
  rw [gaussianReal_map_const_mul,mul_zero,mul_one,E]

theorem initial {f : ℝ → ℝ} (c : Continuous f) (k : HasCompactSupport f) (x : ℝ) :
    Tendsto (fun t => P t f x) (𝓝[>] 0) (𝓝 (f x)) := by
  obtain ⟨B,b⟩ := k.exists_bound_of_continuous c
  have T : Tendsto (fun t => ∫ y, f (a t*x+√(v t)*y) ∂γ) (𝓝[>] 0)
      (𝓝 (∫ _ : ℝ, f x ∂γ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => B) _ _ (integrable_const _)
    · filter_upwards with y
      have C : Continuous (fun t => f (a t*x+√(v t)*y)) := by unfold v a;fun_prop
      simpa [v,a] using C.continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
    · exact Eventually.of_forall fun t => (show Continuous (fun y => f (a t*x+√(v t)*y)) by
        fun_prop).aestronglyMeasurable
    exact Eventually.of_forall fun t => ae_of_all _ fun y => b _
  simp only [integral_const,probReal_univ,one_smul] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (standard ht x c.measurable).symm

theorem smooth {t : ℝ} (h : 0 < t) {f : ℝ → ℝ} (c : ContDiff ℝ ∞ f)
    (k : HasCompactSupport f) : ContDiff ℝ ∞ (P t f) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing f with
  | zero =>
    simp only [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x =>
      (differentiate h x (c.continuous.integrable_of_hasCompactSupport k)).2.continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun x => (differentiate h x
      (c.continuous.integrable_of_hasCompactSupport k)).2.differentiableAt,by simp,?_⟩
    rw [show deriv (P t f) = fun x => a t * P t (deriv f) x from
      funext fun x => core h x (c.of_le (by simp)) k]
    exact contDiff_const.mul (ih (contDiff_infty_iff_deriv.mp c).2 k.deriv)

theorem bounded {f : ℝ → ℝ} (c : Continuous f) (k : HasCompactSupport f) :
    ∃ B : ℝ, ∀ t > 0, ∀ x, ‖P t f x‖ ≤ B := by
  obtain ⟨B,b⟩ := k.exists_bound_of_continuous c
  refine ⟨B,fun t h x => ?_⟩
  rw [transition h]
  apply (norm_integral_le_of_norm_le_const (ae_of_all _ b)).trans
  simp

theorem derivative_bound {f : ℝ → ℝ} (c : ContDiff ℝ ∞ f) (k : HasCompactSupport f) :
    ∃ B : ℝ, ∀ t > 0, ∀ x, ‖deriv (P t f) x‖ ≤ B ∧ ‖deriv (deriv (P t f)) x‖ ≤ B := by
  have d := (contDiff_infty_iff_deriv.mp c).2
  obtain ⟨B,b⟩ := bounded d.continuous k.deriv
  obtain ⟨C,e⟩ := bounded (d.continuous_deriv (by simp)) k.deriv.deriv
  refine ⟨max B C,fun t h x => ?_⟩
  rw [show deriv (P t f) = fun z => a t * P t (deriv f) z from
    funext fun z => core h z (c.of_le (by simp)) k,
    deriv_const_mul _ ((smooth h d k.deriv).differentiable (by simp) x),
    core h x (d.of_le (by simp)) k.deriv]
  have L (y : ℝ) : ‖a t*y‖ ≤ ‖y‖ := by
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (a_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (a_lt h).le
  exact ⟨((L _).trans (b t h x)).trans (le_max_left _ _),
    ((L _).trans ((L _).trans (e t h x))).trans (le_max_right _ _)⟩
end
end LiYau.OU
