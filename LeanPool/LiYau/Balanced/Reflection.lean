/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import LeanPool.LiYau.Balanced.Mixed

/-! # Strict midpoint inequality for a local group product -/

@[expose] public section

open Set Filter Topology Metric
namespace LiYau
noncomputable section
namespace Balanced
variable {X : Type*} [MetricSpace X] [Group X] [IsTopologicalGroup X]

open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem strict {x y z : E} (h : x ≠ z) {C : ℝ} (_p : 0 ≤ C)
    (j : C * ‖z‖ < 1) (b : ‖z - x - y + z‖ ≤ C * ‖x - z‖ * ‖y - z‖) :
    ‖z‖^2 + ‖z‖^2 < ‖x‖^2 + ‖y‖^2 := by
  let d := z-x-y+z
  have a : inner ℝ d z ≤ C * ‖x-z‖ * ‖y-z‖ * ‖z‖ :=
    (le_abs_self _).trans ((norm_inner_le_norm (𝕜:=ℝ) d z).trans (mul_le_mul_of_nonneg_right b
      (norm_nonneg _)))
  have g : 0 < ‖x-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have f : 2 * inner ℝ d z < ‖x-z‖^2 + ‖y-z‖^2 := by
    rcases (norm_nonneg (y-z)).eq_or_lt with l|l
    · rw [← l] at a ⊢
      nlinarith
    · nlinarith [sq_nonneg (‖x-z‖ - ‖y-z‖),mul_lt_mul_of_pos_right j (mul_pos g l)]
  unfold d at f
  rw [inner_add_left,inner_sub_left,inner_sub_left,real_inner_self_eq_norm_sq,
    norm_sub_sq_real,norm_sub_sq_real] at f
  linarith

theorem reflection (M : E × E × E → E) (c : ContDiffAt ℝ ∞ M 0)
    (l : ∀ᶠ p : E × E in 𝓝 0, M (p.1, p.2, p.1) = p.2 ∧ M (p.1, p.1, p.2) = p.2) :
    ∀ᶠ p : E × E × E in 𝓝 0, M p = p.1 → p.2.1 ≠ p.1 →
      ‖p.1‖^2 + ‖p.1‖^2 < ‖p.2.1‖^2 + ‖p.2.2‖^2 := by
  let F := fun p : E × E × E => M p - p.2.1 - p.2.2 + p.1
  have a : ContDiffAt ℝ ∞ F 0 := by unfold F;fun_prop
  obtain ⟨C,p,b⟩ := mixed F a (by
    filter_upwards [l] with ⟨v,x⟩ h
    unfold F
    simp [h.1,h.2])
  have u : ContinuousAt (fun p : E × E × E => C * ‖p.1‖) 0 := by fun_prop
  filter_upwards [b,u.eventually (gt_mem_nhds (a:=(1:ℝ)) (by simp))] with v k i e j
  unfold F at k
  rw [e] at k
  exact strict j p i k

end Balanced
end
end LiYau
