/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.IntrinsicA

/-! # Subquadratic volume transport at fixed positive scale -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t a b c A Λ δ : ℝ} {S : Set ℝ}
  {v : ℝ → X → ℝ} {E : Set X}
namespace Kernel
include K m

open Real

theorem far_volume (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (z : X) (hs : 0 < s) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ≥ s, ∀ y : X,
      1 ≤ B * exp (dist y z ^ 2) * (μ (ball y t)).toReal := by
  let : ProperSpace X := h.intrinsic_proper d m
  have P : 0 < (μ (ball z s)).toReal := (K.intrinsicHeat h d m).V_pos z hs
  let N := 2*A/δ
  let C := (N/s + √Λ)^2 + √Λ * s
  have g := vg_pos (A := A) hδ (thetaA_spec hA).1 1 0
  refine ⟨vg A δ (thetaA A) 1 0 * exp C / (μ (ball z s)).toReal,by positivity,?_⟩
  intro t ht y
  let r := dist y z
  have r0 : 0 ≤ r := dist_nonneg
  have E : ball z s ⊆ ball y (r+s) := by
    intro w hw
    rw [mem_ball,dist_comm]
    exact (dist_triangle y z w).trans_lt (add_lt_add_right (by rwa [dist_comm,← mem_ball]) _)
  have J := (ENNReal.toReal_mono (h.intrinsic_ball_finite d m y (r+s)).ne
    (measure_mono E)).trans (K.volume_growth h d m hA hΛ hδ L y hs (le_add_of_nonneg_left r0))
  have b : ((r+s)/s)^N * exp (√Λ * (r+s)) ≤ exp C * exp (r^2) := by
    have H := Real.log_le_sub_one_of_pos (show 0 < (r+s)/s by positivity)
    rw [show (r+s)/s - 1 = r/s by field_simp; ring] at H
    rw [Real.rpow_def_of_pos (by positivity),← exp_add,← exp_add,Real.exp_le_exp]
    have n : 0 ≤ N := by unfold N; positivity
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_right H n) le_rfl)
    rw [show r/s*N = r*(N/s) by ring]
    unfold C
    nlinarith [sq_nonneg (r-(N/s+√Λ)),sq_nonneg r,sq_nonneg (N/s+√Λ)]
  have l := ENNReal.toReal_mono (h.intrinsic_ball_finite d m y t).ne
    (measure_mono (ball_subset_ball ht (x := y)))
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ P,one_mul]
  apply J.trans
  rw [mul_assoc (vg _ _ _ _ _) (_ ^ _) (exp _),mul_assoc (vg _ _ _ _ _) (exp _) (exp _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left b g.le) l ENNReal.toReal_nonneg (by positivity)
end Kernel
end
end LiYau.FormData.IsDirichlet
