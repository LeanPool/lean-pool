/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.Tent

/-! # Uniform estimates for small-ball averages of the form heat flow -/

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
variable (hc : 1 ≤ c) (Dbl : VolumeBound μ R c)
include Z m hc Dbl

omit Z m hc Dbl [CompleteSpace X] [IsIsometricSMul X X] [μ.IsOpenPosMeasure]
    [μ.IsMulLeftInvariant] [LocallyCompactSpace X] [μ.Regular] [SigmaFinite μ]
    [SecondCountableTopology X] [BorelSpace X] [Group X] [IsTopologicalGroup X] in
theorem heat_norm_order (h : D.IsDirichlet) (ht : 0 ≤ t) {w : Lp ℝ 2 μ}
    (e : ∀ᵐ x ∂μ, 0 ≤ v x ∧ v x ≤ w x) : ‖h.heat t v‖ ≤ ‖h.heat t w‖ := by
  have j := h.heat_sub_ceiling (v:=w) (u:=v) ht le_rfl
    (e.mono fun _ hx => sub_nonpos.mpr hx.2)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [j,h.heat_nonneg ht _ (e.mono fun _ hx => hx.1)] with x hx hy
  rw [Real.norm_of_nonneg hy,Real.norm_eq_abs]
  exact (sub_nonpos.mp hx).trans (le_abs_self _)

theorem average_bound (hr : 0 < r) (j : r ≤ R) (hs : 0 < s) (l : s ≤ R) (v : Lp ℝ 2 μ) :
    |⨍ x in closedBall 1 s, h.heat (r^2) v x ∂μ| ≤
      (2*c * √(4 / μ.real (ball 1 (r/(2*c))))) * ‖v‖ := by
  let : ProperSpace X := h.intrinsic_proper d m
  let U := closedBall (1:X) s
  have k : μ U < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  have u : 0 < μ.real U := ENNReal.toReal_pos (measure_closedBall_pos μ 1 hs).ne' k.ne
  have p := zero_lt_one.trans_le hc
  have A : 0 < μ.real (ball 1 (r/(2*c))) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ (by positivity)).ne'
      (h.intrinsic_ball_finite d m _ _).ne
  obtain ⟨w,i,b⟩ := tent_exists (μ:=μ) hs
  have W := bump_bound Z d m hc Dbl i hr j
  have q : ‖h.heat (r^2) w‖ ≤ √(4 / μ.real (ball 1 (r/(2*c)))) := by
    apply le_sqrt_of_sq_le
    rwa [le_div_iff₀ A,mul_comm]
  let a := indicatorConstLp 2 (show MeasurableSet U from measurableSet_closedBall) k.ne (μ.real U)⁻¹
  have e : ⇑a =ᵐ[μ] U.indicator (fun _ => (μ.real U)⁻¹) := indicatorConstLp_coeFn
  have V : μ.real (ball 1 (2*s)) ≤ c * μ.real U := by
    have g := (Dbl 1 s hs l).trans (mul_le_mul_right
      (measure_mono (show ball 1 s ⊆ U from ball_subset_closedBall)) _)
    have y := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top k.ne) g
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal p.le] at y
  have z : 0 < μ.real (ball 1 (2*s)) :=
    ENNReal.toReal_pos (measure_ball_pos μ 1 (by positivity)).ne' measure_ball_lt_top.ne
  have t : 0 ≤ r^2 := sq_nonneg _
  have L : ‖h.heat (r^2) a‖ ≤ ‖h.heat (r^2) ((2*c) • w)‖ := by
    apply heat_norm_order h t
    filter_upwards [e,b,i.2.2.1,Lp.coeFn_smul (2*c) w] with x hx hy hz he
    rw [he,Pi.smul_apply,smul_eq_mul,hx]
    by_cases y : x ∈ U
    · rw [indicator_of_mem y]
      refine ⟨by positivity, le_trans ?_ (mul_le_mul_of_nonneg_left (hy y) (by positivity))⟩
      field_simp
      linarith
    rw [indicator_of_notMem y]
    exact ⟨le_rfl,by positivity⟩
  change _ ≤ ‖h.heatMap (r^2) ((2*c) • w)‖ at L
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*c)] at L
  have E : (⨍ x in U, h.heat (r^2) v x ∂μ) = inner ℝ (h.heat (r^2) v) a := by
    have measurableU : MeasurableSet U := measurableSet_closedBall
    rw [average_eq,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,
      ← integral_const_mul,← integral_indicator measurableU,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [e] with x hx
    rw [hx]
    by_cases y : x ∈ U
    · simp only [indicator_of_mem y]; simp [Measure.real,RCLike.inner_apply]
    simp only [indicator_of_notMem y]; simp [RCLike.inner_apply]
  rw [E,h.heat_symm t,real_inner_comm]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (L.trans (mul_le_mul_of_nonneg_left q (by positivity))) (norm_nonneg _))

end
end LiYau.FormData.IsDirichlet
