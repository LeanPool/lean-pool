/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.Autocorrelation
public import LeanPool.LiYau.Group.RightControl

/-! # A Nash inequality by averaging translates over a ball -/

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

variable [LocallyCompactSpace X] [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
namespace Kernel
variable (K : h.Kernel p) (L : LeftKernel p)
include K L
variable {w : Lp ℝ 2 μ} {U : Set X}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
include m

section
variable (Z : LeftForm D)
omit K L
include Z

theorem form_group_mean_control (l : D.HasOperator (D.j a) w)
    (e : ⇑(D.j a) =ᵐ[μ] f) (b : ∀ x, |f x| ≤ M) (i : Continuous f)
    (u : Continuous (fun z : X => Z.shift z a))
    (v : μ U < ⊤) (hr : 0 < r) (I : Integrable f μ) (B : (∫ x, |f x| ∂μ) ≤ N)
    (hc : 0 ≤ c) (H : RightControl μ r c) :
    (∫ z in U, f z ^ 2 ∂μ) ≤ r^2 * (c * D.energy a a) + 2*N^2/(μ (ball 1 r)).toReal := by
  let V := ball (1:X) r
  let : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.mpr v.ne
  let : IsFiniteMeasure (μ.restrict V) :=
    isFiniteMeasure_restrict.mpr (h.intrinsic_ball_finite d m 1 r).ne
  have P : 0 < μ.real V := ENNReal.toReal_pos (measure_ball_pos μ _ hr).ne'
    (h.intrinsic_ball_finite d m _ _).ne
  have hN := (integral_nonneg (μ:=μ) fun x => abs_nonneg (f x)).trans B
  have ha := h.nonneg a
  by_cases p : μ U = 0
  · rw [Measure.restrict_eq_zero.mpr p,integral_zero_measure];positivity
  let g := fun z x => f z * f (z*x)
  have J : Integrable (Function.uncurry g) ((μ.restrict U).prod (μ.restrict V)) := by
    refine (integrable_const (M*M)).mono' (Continuous.aestronglyMeasurable
      (by unfold g Function.uncurry;fun_prop)) ?_
    filter_upwards with y
    change ‖f y.1 * f (y.1*y.2)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (b _) (b _) (abs_nonneg _) ((abs_nonneg _).trans (b y.1))
  have A : (∫ x in V, ∫ z in U, g z x ∂μ ∂μ) ≤ N^2 := by
    rw [← integral_integral_swap J]
    refine (integral_mono J.integral_prod_left (I.abs.integrableOn.mul_const N) ?_).trans ?_
    · intro z
      change (∫ x in V, f z * f (z*x) ∂μ) ≤ |f z| * N
      rw [integral_const_mul]
      apply (le_abs_self _).trans
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans ?_) (abs_nonneg _)
      refine (setIntegral_le_integral (I.abs.comp_mul_left z)
        (Eventually.of_forall fun _ => abs_nonneg _)).trans ?_
      rwa [integral_mul_left_eq_self (fun x => |f x|) z]
    rw [integral_mul_const,sq]
    exact mul_le_mul_of_nonneg_right ((setIntegral_le_integral I.abs
      (Eventually.of_forall fun _ => abs_nonneg _)).trans B) hN
  let T := ∫ z in U, f z ^ 2 ∂μ
  have hT : 0 ≤ T := integral_nonneg fun _ => sq_nonneg _
  have E : μ.real V * ((T-r^2*(c * D.energy a a))/2) ≤ N^2 := by
    rw [← smul_eq_mul,← setIntegral_const]
    apply le_trans _ A
    apply integral_mono_ae (integrable_const _) J.integral_prod_right
    filter_upwards [ae_restrict_mem (show MeasurableSet V from measurableSet_ball)] with x hx
    have q := (le_abs_self _).trans (form_correlation_control d m Z l e b i u p v hr x hc
      isOpen_ball (closedBall_subset_ball (mem_ball.mp hx)) (fun y hy => H y (by
        rw [dist_comm]; exact (mem_ball.mp hy).le)))
    have z := q.trans (mul_le_mul_of_nonneg_left (show dist 1 x ≤ r by
      rw [dist_comm];exact (mem_ball.mp hx).le) (by positivity))
    change T - (∫ y in U, g y x ∂μ) ≤ ((T/r+r*(c * D.energy a a))/2)*r at z
    rw [show ((T/r+r*(c * D.energy a a))/2)*r = (T+r^2*(c * D.energy a a))/2 by field_simp] at z
    change (T-r^2*(c * D.energy a a))/2 ≤ ∫ y in U, g y x ∂μ
    linarith
  change T ≤ _ + _ / μ.real V
  rw [← sub_le_iff_le_add',le_div_iff₀ P]
  linarith

end

theorem group_mean_control (l : D.HasOperator (D.j a) w)
    (e : ⇑(D.j a) =ᵐ[μ] f) (b : ∀ x, |f x| ≤ M) (i : Continuous f)
    (u : Continuous (fun z : X => K.translate L z a))
    (v : μ U < ⊤) (hr : 0 < r) (I : Integrable f μ) (B : (∫ x, |f x| ∂μ) ≤ N)
    (hc : 0 ≤ c) (H : RightControl μ r c) :
    (∫ z in U, f z ^ 2 ∂μ) ≤ r^2 * (c * D.energy a a) + 2*N^2/(μ (ball 1 r)).toReal := by
  rw [K.translate_eq_shift] at u
  exact form_group_mean_control d m (K.leftForm L) l e b i u v hr I B hc H

variable [μ.IsMulRightInvariant]
theorem group_mean (l : D.HasOperator (D.j a) w)
    (e : ⇑(D.j a) =ᵐ[μ] f) (b : ∀ x, |f x| ≤ M) (i : Continuous f)
    (u : Continuous (fun z : X => K.translate L z a))
    (v : μ U < ⊤) (hr : 0 < r) (I : Integrable f μ) (B : (∫ x, |f x| ∂μ) ≤ N) :
    (∫ z in U, f z ^ 2 ∂μ) ≤ r^2 * D.energy a a + 2*N^2/(μ (ball 1 r)).toReal := by
  simpa only [one_mul] using K.group_mean_control d L m l e b i u v hr I B
    zero_le_one right_control_one

end Kernel
end
end LiYau.FormData.IsDirichlet
