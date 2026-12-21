/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.NashIterate
public import LeanPool.LiYau.Regular.Small
public import LeanPool.LiYau.EvaluationPositive

/-! # Resolvent barriers exclude exceptional zero rows -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable {r s t : ℝ} {a : F} {o : X}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
namespace Regularity
open Kernel
include m
variable {v : Lp ℝ 2 μ} {b ε : ℝ} {x : X}


variable {η : ℝ}

theorem barrier (p : 0 < η) (H : Small h d R η) (hr : 0 < R) (o : X) :
    ∃ (u z : Lp ℝ 2 μ) (A : ℝ), D.HasOperator u z ∧ 0 < A ∧
      (∀ᵐ x ∂μ, z x ≤ A) ∧ (∀ᵐ x ∂μ, x ∈ ball o (R/2) → 1/4 ≤ u x) := by
  let v := ballInput h d m o R
  let V := μ.real (ball o R)
  have k := h.intrinsic_ball_finite d m o R
  have b : 0 < V := ENNReal.toReal_pos (measure_ball_pos μ o hr).ne' k.ne
  have L := ((tendsto_const_nhds (x:=v)).sub (h.tendsto_j_smooth v)).norm.pow 2
  rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at L
  obtain ⟨A,a,l⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (L.eventually (gt_mem_nhds (show 0 < η*V/4 by positivity)))).exists
  let u := D.j (h.smooth A v)
  let z := h.yosida A v
  have l₀ : ‖v-u‖^2 < η*V/4 := l
  have e : ⇑v =ᵐ[μ] (ball o R).indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  have i : ∀ᵐ x ∂μ, 0 ≤ v x ∧ v x ≤ 1 := by
    filter_upwards [e] with x hx
    by_cases h₀ : x ∈ ball o R <;> simp [hx,h₀]
  let : Fact (0 < A) := ⟨a⟩
  have j : ∀ᵐ x ∂μ, 0 ≤ u x ∧ u x ≤ 1 := by
    unfold u
    rw [h.j_smooth]
    exact h.transported.scaledResolventMap_isSubMarkov μ A
      h.transported_closed h.transported_unit v i
  have E : ∀ᵐ x ∂μ, z x = A*(v x-u x) := by
    filter_upwards [Lp.coeFn_smul A (v-u),Lp.coeFn_sub v u] with x hx hy
    exact hx.trans (congrArg (fun y => A*y) hy)
  have op : D.HasOperator u z := h.smooth_hasOperator a v
  refine ⟨u,z,A,op,a,?_,?_⟩
  · filter_upwards [E,i,j] with x hx hy hz
    rw [hx]
    exact mul_le_of_le_one_right a.le (by linarith [hy.2,hz.1])
  obtain ⟨f,F₀,F₁⟩ := super_of_operator h d (α:=2) (β:=0) (M:=0)
    op k measurableSet_ball (show 0 ≤ (2:ℝ) by norm_num) (by
      filter_upwards [E,j,e] with x hx hy hz hw
      rw [hx,hz,indicator_of_mem hw]
      exact ⟨⟨by linarith [hy.1],by linarith [hy.2]⟩,by nlinarith [hy.2]⟩)
  have J : μ.real (sublevel o R 1 f) ≤ η*V := by
    obtain ⟨I,Q⟩ := sq_L2 (v-u) EventuallyEq.rfl
    have g : (1/2:ℝ)^2*μ.real (sublevel o R 1 f) ≤ ‖v-u‖^2 := by
      rw [← Q]
      refine (rectangle k (level_meas _ _ _ F₀.2.1) inter_subset_left I.integrableOn ?_
        (fun _ => sq_nonneg _)).trans (setIntegral_le_integral I
          (Eventually.of_forall fun _ => sq_nonneg _))
      filter_upwards [e,F₁,Lp.coeFn_sub v u] with x hx hy hz hw
      apply pow_le_pow_left₀ (by norm_num)
      rw [hz,Pi.sub_apply,hx,indicator_of_mem hw.1]
      linarith [hy hw.1,show f x < 1 from hw.2]
    linarith
  have B := H hr le_rfl le_rfl (by simp) F₀ J
  filter_upwards [F₁,B] with x hx hy hz
  linarith [hx (ball_subset_ball (half_le_self hr.le) hz),hy hz]


theorem row_nonzero (p : 0 < η) (H : Small h d R η) (hr : 0 < R)
    (P : EvaluationRows h) (t : ℝ) (ht : 0 < t) (x : X) : P.row t x ≠ 0 := by
  intro e
  obtain ⟨u,z,A,i,a,b,l⟩ := barrier h d m p H hr x
  let s := min (t/2) (1/(8*A))
  have hs : 0 < s := by unfold s; positivity
  have j : s < t := (min_le_left _ _).trans_lt (half_lt_self ht)
  have k : s*A < 1/4 := by
    have q := (le_div_iff₀ (by positivity : 0 < 8*A)).mp (show s ≤ 1/(8*A) from min_le_right _ _)
    linarith
  have r : P.row s x = 0 := by
    apply heat_eq_zero (h := h) (sub_pos.mpr j)
    rw [← P.evolution hs (sub_pos.mpr j),add_sub_cancel,e]
  let g := fun y => inner ℝ u (P.row s y)
  have c : Continuous g := continuous_const.inner (P.continuous _ hs)
  have w : ∀ᵐ y ∂μ, y ∈ ball x (R/2) → 1/4-s*A ≤ g y := by
    filter_upwards [l,h.heat_duhamel_lower hs a.le i b,P.rep s hs u] with y hy he hz h₀
    exact (sub_le_sub_right (hy h₀) _).trans (he.trans_eq hz)
  have q : g x < 1/4-s*A := by unfold g; rw [r,inner_zero_right];linarith
  obtain ⟨y,⟨hy,hz⟩,he⟩ := (Measure.dense_of_ae w).inter_open_nonempty
    (ball x (R/2) ∩ {y | g y < 1/4-s*A}) (isOpen_ball.inter (isOpen_lt c continuous_const))
    ⟨x,mem_ball_self (half_pos hr),q⟩
  exact (he hy).not_gt hz

end Regularity
end
end LiYau.FormData.IsDirichlet
